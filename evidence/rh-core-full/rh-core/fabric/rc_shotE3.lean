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

theorem cs_0 : ((12312677830903/12500000000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (49250711475779/50000000000000)) ∧ ((2155913729673/12500000000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (8623654928001/50000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  have h8 := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h8
  exact h8

theorem cs_1 : ((1356141796977/1562500000000) ≤ Real.cos (2129/4096) ∧ Real.cos (2129/4096) ≤ (43396538338421/50000000000000)) ∧ ((49668520291463/100000000000000) ≤ Real.sin (2129/4096) ∧ Real.sin (2129/4096) ≤ (49668520589129/100000000000000)) := by
  have h0 := trig_base (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (99999974234919/100000000000000) (49999987117461/50000000000000) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/4194304) = (2129/2097152) by norm_num] at h1
  have h2 := trig_dbl (2129/2097152) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) (49999948469851/50000000000000) (19999979387943/20000000000000) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/2097152) = (2129/1048576) by norm_num] at h2
  have h3 := trig_dbl (2129/1048576) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) (781246779369/781250000000) (19999917551857/20000000000000) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/1048576) = (2129/524288) by norm_num] at h3
  have h4 := trig_dbl (2129/524288) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) (3999934041749/4000000000000) (49999175521969/50000000000000) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/524288) = (2129/262144) by norm_num] at h4
  have h5 := trig_dbl (2129/262144) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) (49996702141831/50000000000000) (19998680856903/20000000000000) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/262144) = (2129/131072) by norm_num] at h5
  have h6 := trig_dbl (2129/131072) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) (49986809437393/50000000000000) (99973618878199/100000000000000) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/131072) = (2129/65536) by norm_num] at h6
  have h7 := trig_dbl (2129/65536) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) (49947251668847/50000000000000) (4994725167567/5000000000000) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/65536) = (2129/32768) by norm_num] at h7
  have h8 := trig_dbl (2129/32768) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) (49789229266303/50000000000000) (24894614646769/25000000000000) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/32768) = (2129/16384) by norm_num] at h8
  have h9 := trig_dbl (2129/16384) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) (98320942018773/100000000000000) (98320942234817/100000000000000) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/16384) = (2129/8192) by norm_num] at h9
  have h10 := trig_dbl (2129/8192) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) (2918641796977/3125000000000) (93396538338421/100000000000000) (1356141796977/1562500000000) (43396538338421/50000000000000) (49668520291463/100000000000000) (49668520589129/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/8192) = (2129/4096) by norm_num] at h10
  exact h10

theorem cs_2 : ((4702530263527/5000000000000) ≤ Real.cos (355/1024) ∧ Real.cos (355/1024) ≤ (23512651617409/25000000000000)) ∧ ((6795538223279/20000000000000) ≤ Real.sin (355/1024) ∧ Real.sin (355/1024) ≤ (33977691258053/100000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  have h8 := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h8
  have h9 := trig_dbl (355/2048) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) (9702530263527/10000000000000) (48512651617409/50000000000000) (4702530263527/5000000000000) (23512651617409/25000000000000) (6795538223279/20000000000000) (33977691258053/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/2048) = (355/1024) by norm_num] at h9
  exact h9

theorem cs_3 : ((3237659612521/5000000000000) ≤ Real.cos (3549/4096) ∧ Real.cos (3549/4096) ≤ (1618829959981/2500000000000)) ∧ ((76203826320409/100000000000000) ≤ Real.sin (3549/4096) ∧ Real.sin (3549/4096) ≤ (76203828198377/100000000000000)) := by
  have h0 := trig_base (3549/4194304) (49999982100857/50000000000000) (2499999105043/2500000000000) (84614743623/100000000000000) (84614743629/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3549/4194304) (49999982100857/50000000000000) (2499999105043/2500000000000) (84614743623/100000000000000) (84614743629/100000000000000) (1249999105043/1250000000000) (99999928403453/100000000000000) (624999105043/625000000000) (49999928403453/50000000000000) (21153678333/12500000000000) (169229426677/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/4194304) = (3549/2097152) by norm_num] at h1
  have h2 := trig_dbl (3549/2097152) (624999105043/625000000000) (49999928403453/50000000000000) (21153678333/12500000000000) (169229426677/100000000000000) (19999942722793/20000000000000) (49999856807009/50000000000000) (9999942722793/10000000000000) (24999856807009/25000000000000) (169229184339/50000000000000) (67691673741/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/2097152) = (3549/1048576) by norm_num] at h2
  have h3 := trig_dbl (3549/1048576) (9999942722793/10000000000000) (24999856807009/25000000000000) (169229184339/50000000000000) (67691673741/20000000000000) (4999942722957/5000000000000) (99998854459353/100000000000000) (2499942722957/2500000000000) (49998854459353/50000000000000) (135382572033/20000000000000) (676912860221/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/1048576) = (3549/524288) by norm_num] at h3
  have h4 := trig_dbl (3549/524288) (2499942722957/2500000000000) (49998854459353/50000000000000) (135382572033/20000000000000) (676912860221/100000000000000) (1999908357781/2000000000000) (99995417889903/100000000000000) (999908357781/1000000000000) (49995417889903/50000000000000) (338448675769/25000000000000) (270758940639/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/524288) = (3549/262144) by norm_num] at h4
  have h5 := trig_dbl (3549/262144) (999908357781/1000000000000) (49995417889903/50000000000000) (338448675769/25000000000000) (270758940639/20000000000000) (99981672396029/100000000000000) (49990836199721/50000000000000) (49981672396029/50000000000000) (24990836199721/25000000000000) (54146825533/2000000000000) (541468255387/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/262144) = (3549/131072) by norm_num] at h5
  have h6 := trig_dbl (3549/131072) (49981672396029/50000000000000) (24990836199721/25000000000000) (54146825533/2000000000000) (541468255387/20000000000000) (49963351510079/50000000000000) (49963351516903/50000000000000) (24963351510079/25000000000000) (24963351516903/25000000000000) (108253955803/2000000000000) (5412697791091/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/131072) = (3549/65536) by norm_num] at h6
  have h7 := trig_dbl (3549/65536) (24963351510079/25000000000000) (24963351516903/25000000000000) (108253955803/2000000000000) (5412697791091/100000000000000) (49853513489261/50000000000000) (19941405406607/20000000000000) (24853513489261/25000000000000) (9941405406607/10000000000000) (10809526204267/100000000000000) (5404763104551/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/65536) = (3549/32768) by norm_num] at h7
  have h8 := trig_dbl (3549/32768) (24853513489261/25000000000000) (9941405406607/10000000000000) (10809526204267/100000000000000) (5404763104551/50000000000000) (4941577062087/5000000000000) (19766308291703/20000000000000) (2441577062087/2500000000000) (9766308291703/10000000000000) (21492376426421/100000000000000) (10746188229803/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/32768) = (3549/16384) by norm_num] at h8
  have h9 := trig_dbl (3549/16384) (2441577062087/2500000000000) (9766308291703/10000000000000) (21492376426421/100000000000000) (10746188229803/50000000000000) (381523107207/400000000000) (95380777648587/100000000000000) (181523107207/200000000000) (45380777648587/50000000000000) (41980234633991/100000000000000) (41980234885171/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/16384) = (3549/8192) by norm_num] at h9
  have h10 := trig_dbl (3549/8192) (181523107207/200000000000) (45380777648587/50000000000000) (41980234633991/100000000000000) (41980234885171/100000000000000) (8237659612521/10000000000000) (4118829959981/5000000000000) (3237659612521/5000000000000) (1618829959981/2500000000000) (76203826320409/100000000000000) (76203828198377/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3549/8192) = (3549/4096) by norm_num] at h10
  exact h10

theorem cs_4 : ((10746358356689/25000000000000) ≤ Real.cos (2307/2048) ∧ Real.cos (2307/2048) ≤ (2686590149513/6250000000000)) ∧ ((90289821584147/100000000000000) ≤ Real.sin (2307/2048) ∧ Real.sin (2307/2048) ≤ (45144912639797/50000000000000)) := by
  have h0 := trig_base (2307/4194304) (49999992436629/50000000000000) (4999999243663/5000000000000) (1718848857/3125000000000) (27501581713/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2307/4194304) (49999992436629/50000000000000) (4999999243663/5000000000000) (1718848857/3125000000000) (27501581713/50000000000000) (49999984873259/50000000000000) (99999969746523/100000000000000) (24999984873259/25000000000000) (49999969746523/50000000000000) (110006310207/100000000000000) (27501577553/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/4194304) = (2307/2097152) by norm_num] at h1
  have h2 := trig_dbl (2307/2097152) (24999984873259/25000000000000) (49999969746523/50000000000000) (110006310207/100000000000000) (27501577553/25000000000000) (24999969746527/25000000000000) (99999878986129/100000000000000) (12499969746527/12500000000000) (49999878986129/50000000000000) (220012487291/100000000000000) (110006243651/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/2097152) = (2307/1048576) by norm_num] at h2
  have h3 := trig_dbl (2307/1048576) (12499969746527/12500000000000) (49999878986129/50000000000000) (220012487291/100000000000000) (110006243651/50000000000000) (99999515945017/100000000000000) (49999757972551/50000000000000) (49999515945017/50000000000000) (24999757972551/25000000000000) (440023909599/100000000000000) (220011954811/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/1048576) = (2307/524288) by norm_num] at h3
  have h4 := trig_dbl (2307/524288) (49999515945017/50000000000000) (24999757972551/25000000000000) (440023909599/100000000000000) (220011954811/50000000000000) (156246974671/156250000000) (99998063789781/100000000000000) (78121974671/78125000000) (49998063789781/50000000000000) (880039299367/100000000000000) (176007859883/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/524288) = (2307/262144) by norm_num] at h4
  have h5 := trig_dbl (2307/262144) (78121974671/78125000000) (49998063789781/50000000000000) (880039299367/100000000000000) (176007859883/20000000000000) (24998063826929/25000000000000) (99992255309081/100000000000000) (12498063826929/12500000000000) (49992255309081/50000000000000) (880005220539/50000000000000) (1760010441187/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/262144) = (2307/131072) by norm_num] at h5
  have h6 := trig_dbl (2307/131072) (12498063826929/12500000000000) (49992255309081/50000000000000) (880005220539/50000000000000) (1760010441187/100000000000000) (49984511815037/50000000000000) (49984511817767/50000000000000) (24984511815037/25000000000000) (24984511817767/25000000000000) (439934456573/12500000000000) (3519475652899/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/131072) = (2307/65536) by norm_num] at h6
  have h7 := trig_dbl (2307/65536) (24984511815037/25000000000000) (24984511817767/25000000000000) (439934456573/12500000000000) (3519475652899/100000000000000) (19975226580343/20000000000000) (99876132923543/100000000000000) (9975226580343/10000000000000) (49876132923543/50000000000000) (7034590481977/100000000000000) (439661905211/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/65536) = (2307/32768) by norm_num] at h7
  have h8 := trig_dbl (2307/32768) (9975226580343/10000000000000) (49876132923543/50000000000000) (7034590481977/100000000000000) (439661905211/6250000000000) (99505145329181/100000000000000) (49752572708139/50000000000000) (49505145329181/50000000000000) (24752572708139/25000000000000) (1754290848941/12500000000000) (14034326800463/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/32768) = (2307/16384) by norm_num] at h8
  have h9 := trig_dbl (2307/16384) (49505145329181/50000000000000) (24752572708139/25000000000000) (1754290848941/12500000000000) (14034326800463/100000000000000) (98030376562533/100000000000000) (49015188453737/50000000000000) (48030376562533/50000000000000) (24015188453737/25000000000000) (3473856937059/12500000000000) (1389542778153/5000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/16384) = (2307/8192) by norm_num] at h9
  have h10 := trig_dbl (2307/8192) (48030376562533/50000000000000) (24015188453737/25000000000000) (3473856937059/12500000000000) (1389542778153/5000000000000) (23069170727387/25000000000000) (92276684234961/100000000000000) (10569170727387/12500000000000) (42276684234961/50000000000000) (53392210179619/100000000000000) (26696105345499/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/8192) = (2307/4096) by norm_num] at h10
  have h11 := trig_dbl (2307/4096) (10569170727387/12500000000000) (42276684234961/50000000000000) (53392210179619/100000000000000) (26696105345499/50000000000000) (35746358356689/50000000000000) (8936590149513/12500000000000) (10746358356689/25000000000000) (2686590149513/6250000000000) (90289821584147/100000000000000) (45144912639797/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2307/4096) = (2307/2048) by norm_num] at h11
  exact h11

theorem cs_5 : ((167451358399/625000000000) ≤ Real.cos (5323/4096) ∧ Real.cos (5323/4096) ≤ (13396114370387/50000000000000)) ∧ ((96344050573799/100000000000000) ≤ Real.sin (5323/4096) ∧ Real.sin (5323/4096) ≤ (96344056180317/100000000000000)) := by
  have h0 := trig_base (5323/8388608) (99999979867247/100000000000000) (399999919469/400000000000) (7931887571/12500000000000) (63455100571/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5323/8388608) (99999979867247/100000000000000) (399999919469/400000000000) (7931887571/12500000000000) (63455100571/100000000000000) (49999979867249/50000000000000) (19999991946901/20000000000000) (24999979867249/25000000000000) (9999991946901/10000000000000) (25382035117/20000000000000) (15863771949/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/8388608) = (5323/4194304) by norm_num] at h1
  have h2 := trig_dbl (5323/4194304) (24999979867249/25000000000000) (9999991946901/10000000000000) (25382035117/20000000000000) (15863771949/12500000000000) (12499979867257/12500000000000) (19999967787617/20000000000000) (6249979867257/6250000000000) (9999967787617/10000000000000) (50764029353/20000000000000) (12691007339/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/4194304) = (5323/2097152) by norm_num] at h2
  have h3 := trig_dbl (5323/2097152) (6249979867257/6250000000000) (9999967787617/10000000000000) (50764029353/20000000000000) (12691007339/5000000000000) (99999355753261/100000000000000) (49999677876689/50000000000000) (49999355753261/50000000000000) (24999677876689/25000000000000) (507638658299/100000000000000) (50763865833/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/2097152) = (5323/1048576) by norm_num] at h3
  have h4 := trig_dbl (5323/1048576) (49999355753261/50000000000000) (24999677876689/25000000000000) (507638658299/100000000000000) (50763865833/10000000000000) (49998711514823/50000000000000) (19999484606023/20000000000000) (24998711514823/25000000000000) (9999484606023/10000000000000) (203052846963/20000000000000) (1015264234881/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/1048576) = (5323/524288) by norm_num] at h4
  have h5 := trig_dbl (5323/524288) (24998711514823/25000000000000) (9999484606023/10000000000000) (203052846963/20000000000000) (1015264234881/100000000000000) (19997938476843/20000000000000) (99989692386091/100000000000000) (9997938476843/10000000000000) (49989692386091/50000000000000) (507605954349/25000000000000) (507605954387/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/524288) = (5323/262144) by norm_num] at h5
  have h6 := trig_dbl (5323/262144) (9997938476843/10000000000000) (49989692386091/50000000000000) (507605954349/25000000000000) (507605954387/25000000000000) (99958773786737/100000000000000) (99958773794241/100000000000000) (49958773786737/50000000000000) (49958773794241/50000000000000) (253750655103/6250000000000) (812002096421/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/262144) = (5323/131072) by norm_num] at h6
  have h7 := trig_dbl (5323/131072) (49958773786737/50000000000000) (49958773794241/50000000000000) (253750655103/6250000000000) (812002096421/20000000000000) (49917581565487/50000000000000) (49917581580483/50000000000000) (24917581565487/25000000000000) (24917581580483/25000000000000) (8113325808977/100000000000000) (811332581111/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/131072) = (5323/65536) by norm_num] at h7
  have h8 := trig_dbl (5323/65536) (24917581565487/25000000000000) (24917581580483/25000000000000) (8113325808977/100000000000000) (811332581111/10000000000000) (99341739371631/100000000000000) (19868347898241/20000000000000) (49341739371631/50000000000000) (9868347898241/10000000000000) (4043289152251/25000000000000) (1617315662299/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/65536) = (5323/32768) by norm_num] at h8
  have h9 := trig_dbl (5323/32768) (49341739371631/50000000000000) (9868347898241/10000000000000) (4043289152251/25000000000000) (1617315662299/10000000000000) (48692144884359/50000000000000) (48692145120359/50000000000000) (23692144884359/25000000000000) (23692145120359/25000000000000) (31920467128721/100000000000000) (15960233616841/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/32768) = (5323/16384) by norm_num] at h9
  have h10 := trig_dbl (5323/16384) (23692144884359/25000000000000) (23692145120359/25000000000000) (31920467128721/100000000000000) (15960233616841/50000000000000) (89810836675433/100000000000000) (17962167692933/20000000000000) (39810836675433/50000000000000) (7962167692933/10000000000000) (30250573279603/50000000000000) (12100229472161/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/16384) = (5323/8192) by norm_num] at h10
  have h11 := trig_dbl (5323/8192) (39810836675433/50000000000000) (7962167692933/10000000000000) (30250573279603/50000000000000) (12100229472161/20000000000000) (792451358399/1250000000000) (63396114370387/100000000000000) (167451358399/625000000000) (13396114370387/50000000000000) (96344050573799/100000000000000) (96344056180317/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5323/8192) = (5323/4096) by norm_num] at h11
  exact h11

theorem cs_6 : ((700626747273/2000000000000) ≤ Real.cos (621/512) ∧ Real.cos (621/512) ≤ (4378918250157/12500000000000)) ∧ ((93663251926783/100000000000000) ≤ Real.sin (621/512) ∧ Real.sin (621/512) ≤ (23415813955611/25000000000000)) := by
  have h0 := trig_base (621/1048576) (99999982463077/100000000000000) (99999982463079/100000000000000) (29611585793/50000000000000) (14805792897/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (621/1048576) (99999982463077/100000000000000) (99999982463079/100000000000000) (29611585793/50000000000000) (14805792897/25000000000000) (99999964926157/100000000000000) (49999982463081/50000000000000) (49999964926157/50000000000000) (24999982463081/25000000000000) (148057903/125000000000) (23689264481/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/1048576) = (621/524288) by norm_num] at h1
  have h2 := trig_dbl (621/524288) (49999964926157/50000000000000) (24999982463081/25000000000000) (148057903/125000000000) (23689264481/20000000000000) (99999859704677/100000000000000) (49999929852349/50000000000000) (49999859704677/50000000000000) (24999929852349/25000000000000) (1895139829/800000000000) (59223119659/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/524288) = (621/262144) by norm_num] at h2
  have h3 := trig_dbl (621/262144) (49999859704677/50000000000000) (24999929852349/25000000000000) (1895139829/800000000000) (59223119659/25000000000000) (19999887763899/20000000000000) (4999971940979/5000000000000) (9999887763899/10000000000000) (2499971940979/2500000000000) (473783627853/100000000000000) (118445906969/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/262144) = (621/131072) by norm_num] at h3
  have h4 := trig_dbl (621/131072) (9999887763899/10000000000000) (2499971940979/2500000000000) (473783627853/100000000000000) (118445906969/25000000000000) (6249859705661/6250000000000) (99997755290917/100000000000000) (3124859705661/3125000000000) (49997755290917/50000000000000) (47377831029/5000000000000) (947556620629/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/131072) = (621/65536) by norm_num] at h4
  have h5 := trig_dbl (621/65536) (3124859705661/3125000000000) (49997755290917/50000000000000) (47377831029/5000000000000) (947556620629/100000000000000) (24997755340963/25000000000000) (99991021365217/100000000000000) (12497755340963/12500000000000) (49991021365217/50000000000000) (473757040397/25000000000000) (18950281617/1000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/65536) = (621/32768) by norm_num] at h5
  have h6 := trig_dbl (621/32768) (12497755340963/12500000000000) (49991021365217/50000000000000) (473757040397/25000000000000) (18950281617/1000000000000) (24991022170011/25000000000000) (1561938885711/1562500000000) (12491022170011/12500000000000) (780688885711/781250000000) (3789375732441/100000000000000) (378937573277/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/32768) = (621/16384) by norm_num] at h6
  have h7 := trig_dbl (621/16384) (12491022170011/12500000000000) (780688885711/781250000000) (3789375732441/100000000000000) (378937573277/10000000000000) (24964101576273/25000000000000) (99856406326917/100000000000000) (12464101576273/12500000000000) (49856406326917/50000000000000) (7573308205507/100000000000000) (7573308206993/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/16384) = (621/8192) by norm_num] at h7
  have h8 := trig_dbl (621/8192) (12464101576273/12500000000000) (49856406326917/50000000000000) (7573308205507/100000000000000) (7573308206993/100000000000000) (3107076562073/3125000000000) (49713225036693/50000000000000) (1544576562073/1562500000000) (24713225036693/25000000000000) (15103117238697/100000000000000) (15103117248273/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/8192) = (621/4096) by norm_num] at h8
  have h9 := trig_dbl (621/4096) (1544576562073/1562500000000) (24713225036693/25000000000000) (15103117238697/100000000000000) (15103117248273/100000000000000) (9771895833007/10000000000000) (97718958674277/100000000000000) (4771895833007/5000000000000) (47718958674277/50000000000000) (29859738753449/100000000000000) (29859738824971/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/4096) = (621/2048) by norm_num] at h9
  have h10 := trig_dbl (621/2048) (4771895833007/5000000000000) (47718958674277/50000000000000) (29859738753449/100000000000000) (29859738824971/100000000000000) (45541979682139/50000000000000) (18216792135659/20000000000000) (20541979682139/25000000000000) (8216792135659/10000000000000) (7124378146613/12500000000000) (2849751286027/5000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/2048) = (621/1024) by norm_num] at h10
  have h11 := trig_dbl (621/1024) (20541979682139/25000000000000) (8216792135659/10000000000000) (7124378146613/12500000000000) (2849751286027/5000000000000) (2700626747273/4000000000000) (16878918250157/25000000000000) (700626747273/2000000000000) (4378918250157/12500000000000) (93663251926783/100000000000000) (23415813955611/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(621/1024) = (621/512) by norm_num] at h11
  exact h11

theorem cs_7 : ((2443488801721/25000000000000) ≤ Real.cos (6033/4096) ∧ Real.cos (6033/4096) ≤ (97739684119/1000000000000)) ∧ ((49760598227969/50000000000000) ≤ Real.sin (6033/4096) ∧ Real.sin (6033/4096) ≤ (3980848165251/4000000000000)) := by
  have h0 := trig_base (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (24999987069157/25000000000000) (99999948276637/100000000000000) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8388608) = (6033/4194304) by norm_num] at h1
  have h2 := trig_dbl (6033/4194304) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) (99999793106619/100000000000000) (3124993534583/3125000000000) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/4194304) = (6033/2097152) by norm_num] at h2
  have h3 := trig_dbl (6033/2097152) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) (24999793107047/25000000000000) (99999172428337/100000000000000) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/2097152) = (6033/1048576) by norm_num] at h3
  have h4 := trig_dbl (6033/1048576) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) (99996689740147/100000000000000) (99996689740743/100000000000000) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/1048576) = (6033/524288) by norm_num] at h4
  have h5 := trig_dbl (6033/524288) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) (999867593989/1000000000000) (19997351880257/20000000000000) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/524288) = (6033/262144) by norm_num] at h5
  have h6 := trig_dbl (6033/262144) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) (4997352230407/5000000000000) (99947044617679/100000000000000) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/262144) = (6033/131072) by norm_num] at h6
  have h7 := trig_dbl (6033/131072) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) (99788290603501/100000000000000) (99788290641617/100000000000000) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/131072) = (6033/65536) by norm_num] at h7
  have h8 := trig_dbl (6033/65536) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) (49577477624373/50000000000000) (49577477700283/50000000000000) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/65536) = (6033/32768) by norm_num] at h8
  have h9 := trig_dbl (6033/32768) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) (12081048127531/12500000000000) (48324192808633/50000000000000) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/32768) = (6033/16384) by norm_num] at h9
  have h10 := trig_dbl (6033/16384) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) (87042872999891/100000000000000) (43521437613943/50000000000000) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/16384) = (6033/8192) by norm_num] at h10
  have h11 := trig_dbl (6033/8192) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) (27443488801721/50000000000000) (1097739684119/2000000000000) (2443488801721/25000000000000) (97739684119/1000000000000) (49760598227969/50000000000000) (3980848165251/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8192) = (6033/4096) by norm_num] at h11
  exact h11

theorem cs_8 : ((-753724914773/10000000000000) ≤ Real.cos (6743/4096) ∧ Real.cos (6743/4096) ≤ (-471077013003/6250000000000)) ∧ ((49857768392431/50000000000000) ≤ Real.sin (6743/4096) ∧ Real.sin (6743/4096) ≤ (49857774181279/50000000000000)) := by
  have h0 := trig_base (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (4999996769301/5000000000000) (99999935386033/100000000000000) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8388608) = (6743/4194304) by norm_num] at h1
  have h2 := trig_dbl (6743/4194304) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) (49999870772123/50000000000000) (99999741544299/100000000000000) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/4194304) = (6743/2097152) by norm_num] at h2
  have h3 := trig_dbl (6743/2097152) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) (19999793235931/20000000000000) (24999741544967/25000000000000) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/2097152) = (6743/1048576) by norm_num] at h3
  have h4 := trig_dbl (6743/1048576) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) (99995864761371/100000000000000) (6249741547639/6250000000000) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/1048576) = (6743/524288) by norm_num] at h4
  have h5 := trig_dbl (6743/524288) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) (99983459729491/100000000000000) (12497932466613/12500000000000) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/524288) = (6743/262144) by norm_num] at h5
  have h6 := trig_dbl (6743/262144) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) (19986769972237/20000000000000) (49966924937417/50000000000000) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/262144) = (6743/131072) by norm_num] at h6
  have h7 := trig_dbl (6743/131072) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) (49867787239187/50000000000000) (99735574532899/100000000000000) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/131072) = (6743/65536) by norm_num] at h7
  have h8 := trig_dbl (6743/65536) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) (19789018949551/20000000000000) (98945094964703/100000000000000) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/65536) = (6743/32768) by norm_num] at h8
  have h9 := trig_dbl (6743/32768) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) (23956222998667/25000000000000) (11978111605519/12500000000000) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/32768) = (6743/16384) by norm_num] at h9
  have h10 := trig_dbl (6743/16384) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) (83996829052919/100000000000000) (83996832167121/100000000000000) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/16384) = (6743/8192) by norm_num] at h10
  have h11 := trig_dbl (6743/8192) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) (9246275085227/20000000000000) (5778922986997/12500000000000) (-753724914773/10000000000000) (-471077013003/6250000000000) (49857768392431/50000000000000) (49857774181279/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8192) = (6743/4096) by norm_num] at h11
  exact h11

theorem cs_9 : ((-1019435844429/5000000000000) ≤ Real.cos (7275/4096) ∧ Real.cos (7275/4096) ≤ (-5097174791597/25000000000000)) ∧ ((97899431402027/100000000000000) ≤ Real.sin (7275/4096) ∧ Real.sin (7275/4096) ≤ (97899445078771/100000000000000)) := by
  have h0 := trig_base (7275/8388608) (49999981197039/50000000000000) (19999992478817/20000000000000) (43362373637/50000000000000) (1084059341/1250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7275/8388608) (49999981197039/50000000000000) (19999992478817/20000000000000) (43362373637/50000000000000) (1084059341/1250000000000) (9999992478817/10000000000000) (19999984957637/20000000000000) (4999992478817/5000000000000) (9999984957637/10000000000000) (4336235733/2500000000000) (173449429333/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/8388608) = (7275/4194304) by norm_num] at h1
  have h2 := trig_dbl (7275/4194304) (4999992478817/5000000000000) (9999984957637/10000000000000) (4336235733/2500000000000) (173449429333/100000000000000) (49999849576453/50000000000000) (99999699152967/100000000000000) (24999849576453/25000000000000) (49999699152967/50000000000000) (173449168411/50000000000000) (346898336849/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/4194304) = (7275/2097152) by norm_num] at h2
  have h3 := trig_dbl (7275/2097152) (24999849576453/25000000000000) (49999699152967/50000000000000) (173449168411/50000000000000) (346898336849/100000000000000) (24999699153811/25000000000000) (99998796615489/100000000000000) (12499699153811/12500000000000) (49998796615489/50000000000000) (693792499109/100000000000000) (138758499833/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/2097152) = (7275/1048576) by norm_num] at h3
  have h4 := trig_dbl (7275/1048576) (12499699153811/12500000000000) (49998796615489/50000000000000) (693792499109/100000000000000) (138758499833/20000000000000) (99995186518901/100000000000000) (49997593259941/50000000000000) (49995186518901/50000000000000) (24997593259941/25000000000000) (277510320449/20000000000000) (277510320473/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/1048576) = (7275/524288) by norm_num] at h4
  have h5 := trig_dbl (7275/524288) (49995186518901/50000000000000) (24997593259941/25000000000000) (277510320449/20000000000000) (277510320473/20000000000000) (24995186750597/25000000000000) (12497593375789/12500000000000) (12495186750597/12500000000000) (6247593375789/6250000000000) (2774836046353/100000000000000) (346854505831/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/524288) = (7275/262144) by norm_num] at h5
  have h6 := trig_dbl (7275/262144) (12495186750597/12500000000000) (6247593375789/6250000000000) (2774836046353/100000000000000) (346854505831/12500000000000) (24980750709167/25000000000000) (99923002852359/100000000000000) (12480750709167/12500000000000) (49923002852359/50000000000000) (1109507027247/20000000000000) (5547535137261/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/262144) = (7275/131072) by norm_num] at h6
  have h7 := trig_dbl (7275/131072) (12480750709167/12500000000000) (49923002852359/50000000000000) (1109507027247/20000000000000) (5547535137261/100000000000000) (49846124244599/50000000000000) (49846124275933/50000000000000) (24846124244599/25000000000000) (24846124275933/25000000000000) (11077984493711/100000000000000) (5538992249621/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/131072) = (7275/65536) by norm_num] at h7
  have h8 := trig_dbl (7275/65536) (24846124244599/25000000000000) (24846124275933/25000000000000) (11077984493711/100000000000000) (5538992249621/50000000000000) (12346597799561/12500000000000) (49386391322809/50000000000000) (6096597799561/6250000000000) (24386391322809/25000000000000) (11009799164419/50000000000000) (22019598367603/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/65536) = (7275/32768) by norm_num] at h8
  have h9 := trig_dbl (7275/32768) (6096597799561/6250000000000) (24386391322809/25000000000000) (11009799164419/50000000000000) (22019598367603/100000000000000) (47575686053903/50000000000000) (23787843269967/25000000000000) (22575686053903/25000000000000) (11287843269967/12500000000000) (42958283110019/100000000000000) (42958283405077/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/32768) = (7275/16384) by norm_num] at h9
  have h10 := trig_dbl (7275/16384) (22575686053903/25000000000000) (11287843269967/12500000000000) (42958283110019/100000000000000) (42958283405077/100000000000000) (40772928064351/50000000000000) (40772929819949/50000000000000) (15772928064351/25000000000000) (15772929819949/25000000000000) (77585017032517/100000000000000) (38792509617867/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/16384) = (7275/8192) by norm_num] at h10
  have h11 := trig_dbl (7275/8192) (15772928064351/25000000000000) (15772929819949/25000000000000) (77585017032517/100000000000000) (38792509617867/50000000000000) (3980564155571/10000000000000) (19902825208403/50000000000000) (-1019435844429/5000000000000) (-5097174791597/25000000000000) (97899431402027/100000000000000) (97899445078771/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7275/8192) = (7275/4096) by norm_num] at h11
  exact h11

theorem cs_10 : ((-14393253337419/50000000000000) ≤ Real.cos (3815/2048) ∧ Real.cos (3815/2048) ≤ (-7196621997211/25000000000000)) ∧ ((95767090185041/100000000000000) ≤ Real.sin (3815/2048) ∧ Real.sin (3815/2048) ≤ (95767105842671/100000000000000)) := by
  have h0 := trig_base (3815/4194304) (99999958634401/100000000000000) (99999958634409/100000000000000) (45478337691/50000000000000) (9095667539/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3815/4194304) (99999958634401/100000000000000) (99999958634409/100000000000000) (45478337691/50000000000000) (9095667539/10000000000000) (99999917268819/100000000000000) (24999979317209/25000000000000) (49999917268819/50000000000000) (12499979317209/12500000000000) (90956637757/50000000000000) (181913275531/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/4194304) = (3815/2097152) by norm_num] at h1
  have h2 := trig_dbl (3815/2097152) (49999917268819/50000000000000) (12499979317209/12500000000000) (90956637757/50000000000000) (181913275531/100000000000000) (99999669075549/100000000000000) (49999834537809/50000000000000) (49999669075549/50000000000000) (24999834537809/25000000000000) (363825949031/100000000000000) (363825949067/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/2097152) = (3815/1048576) by norm_num] at h2
  have h3 := trig_dbl (3815/1048576) (49999669075549/50000000000000) (24999834537809/25000000000000) (363825949031/100000000000000) (363825949067/100000000000000) (6249917269161/6250000000000) (99998676306853/100000000000000) (3124917269161/3125000000000) (49998676306853/50000000000000) (145529416421/20000000000000) (727647082179/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/1048576) = (3815/524288) by norm_num] at h3
  have h4 := trig_dbl (3815/524288) (3124917269161/3125000000000) (49998676306853/50000000000000) (145529416421/20000000000000) (727647082179/100000000000000) (9999470529639/10000000000000) (99994705297499/100000000000000) (4999470529639/5000000000000) (49994705297499/50000000000000) (1455255636943/100000000000000) (14552556371/1000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/524288) = (3815/262144) by norm_num] at h4
  have h5 := trig_dbl (3815/262144) (4999470529639/5000000000000) (49994705297499/50000000000000) (1455255636943/100000000000000) (14552556371/1000000000000) (19995764461383/20000000000000) (99978822311351/100000000000000) (9995764461383/10000000000000) (49978822311351/50000000000000) (582040613599/20000000000000) (1455101534187/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/262144) = (3815/131072) by norm_num] at h5
  have h6 := trig_dbl (3815/131072) (9995764461383/10000000000000) (49978822311351/50000000000000) (582040613599/20000000000000) (1455101534187/50000000000000) (99915307167447/100000000000000) (3122353349537/3125000000000) (49915307167447/50000000000000) (1559853349537/1562500000000) (2908970440247/50000000000000) (5817940881769/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/131072) = (3815/65536) by norm_num] at h6
  have h7 := trig_dbl (3815/65536) (49915307167447/50000000000000) (1559853349537/1562500000000) (2908970440247/50000000000000) (5817940881769/100000000000000) (99661515584823/100000000000000) (24915378913913/25000000000000) (49661515584823/50000000000000) (12415378913913/12500000000000) (2904043061319/25000000000000) (232323445039/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/65536) = (3815/32768) by norm_num] at h7
  have h8 := trig_dbl (3815/32768) (49661515584823/50000000000000) (12415378913913/12500000000000) (2904043061319/25000000000000) (232323445039/2000000000000) (3082832662727/3125000000000) (98650645488663/100000000000000) (1520332662727/1562500000000) (48650645488663/50000000000000) (2307506875979/10000000000000) (23075068805959/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/32768) = (3815/16384) by norm_num] at h8
  have h9 := trig_dbl (3815/16384) (1520332662727/1562500000000) (48650645488663/50000000000000) (2307506875979/10000000000000) (23075068805959/100000000000000) (94675411163323/100000000000000) (94675412258543/100000000000000) (44675411163323/50000000000000) (44675412258543/50000000000000) (4490467933463/10000000000000) (44904679684209/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/16384) = (3815/8192) by norm_num] at h9
  have h10 := trig_dbl (3815/8192) (44675411163323/50000000000000) (44675412258543/50000000000000) (4490467933463/10000000000000) (44904679684209/100000000000000) (39917847252239/50000000000000) (79835698418831/100000000000000) (14917847252239/25000000000000) (29835698418831/50000000000000) (8024540049727/10000000000000) (16049080617839/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/8192) = (3815/4096) by norm_num] at h10
  have h11 := trig_dbl (3815/4096) (14917847252239/25000000000000) (29835698418831/50000000000000) (8024540049727/10000000000000) (16049080617839/20000000000000) (35606746662581/100000000000000) (17803378002789/50000000000000) (-14393253337419/50000000000000) (-7196621997211/25000000000000) (95767090185041/100000000000000) (95767105842671/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3815/4096) = (3815/2048) by norm_num] at h11
  exact h11

theorem cs_11 : ((-2462254968823/10000000000000) ≤ Real.cos (7453/4096) ∧ Real.cos (7453/4096) ≤ (-6155632580687/25000000000000)) ∧ ((96921248210173/100000000000000) ≤ Real.sin (7453/4096) ∧ Real.sin (7453/4096) ≤ (96921263781361/100000000000000)) := by
  have h0 := trig_base (7453/8388608) (9999996053133/10000000000000) (49999980265669/50000000000000) (8884667181/10000000000000) (88846671817/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7453/8388608) (9999996053133/10000000000000) (49999980265669/50000000000000) (8884667181/10000000000000) (88846671817/100000000000000) (3999996842507/4000000000000) (24999980265673/25000000000000) (1999996842507/2000000000000) (12499980265673/12500000000000) (88846636743/50000000000000) (177693273501/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/8388608) = (7453/4194304) by norm_num] at h1
  have h2 := trig_dbl (7453/4194304) (1999996842507/2000000000000) (12499980265673/12500000000000) (88846636743/50000000000000) (177693273501/100000000000000) (99999684250949/100000000000000) (49999842125509/50000000000000) (49999684250949/50000000000000) (24999842125509/25000000000000) (177692992953/50000000000000) (355385985937/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/4194304) = (7453/2097152) by norm_num] at h2
  have h3 := trig_dbl (7453/2097152) (49999684250949/50000000000000) (24999842125509/25000000000000) (177692992953/50000000000000) (355385985937/100000000000000) (99998737007783/100000000000000) (4999936850403/5000000000000) (49998737007783/50000000000000) (2499936850403/2500000000000) (7107674833/1000000000000) (177691870841/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/2097152) = (7453/1048576) by norm_num] at h3
  have h4 := trig_dbl (7453/1048576) (49998737007783/50000000000000) (2499936850403/2500000000000) (7107674833/1000000000000) (177691870841/25000000000000) (99994948094937/100000000000000) (49997474048023/50000000000000) (49994948094937/50000000000000) (24997474048023/25000000000000) (44421845589/3125000000000) (177687382373/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/1048576) = (7453/524288) by norm_num] at h4
  have h5 := trig_dbl (7453/524288) (49994948094937/50000000000000) (24997474048023/25000000000000) (44421845589/3125000000000) (177687382373/12500000000000) (99979793400617/100000000000000) (49989896702527/50000000000000) (49979793400617/50000000000000) (24989896702527/25000000000000) (710677716641/25000000000000) (28427108669/1000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/524288) = (7453/262144) by norm_num] at h5
  have h6 := trig_dbl (7453/262144) (49979793400617/50000000000000) (24989896702527/25000000000000) (710677716641/25000000000000) (28427108669/1000000000000) (49959594967367/50000000000000) (24979797488119/25000000000000) (24959594967367/25000000000000) (12479797488119/12500000000000) (2841562036171/50000000000000) (5683124073519/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/262144) = (7453/131072) by norm_num] at h6
  have h7 := trig_dbl (7453/131072) (24959594967367/25000000000000) (12479797488119/12500000000000) (2841562036171/50000000000000) (5683124073519/100000000000000) (99677020949601/100000000000000) (12459627627557/12500000000000) (49677020949601/50000000000000) (6209627627557/6250000000000) (2269575599919/20000000000000) (567393900299/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/131072) = (7453/65536) by norm_num] at h7
  have h8 := trig_dbl (7453/65536) (49677020949601/50000000000000) (6209627627557/6250000000000) (2269575599919/20000000000000) (567393900299/5000000000000) (98712256417083/100000000000000) (49356128349337/50000000000000) (48712256417083/50000000000000) (24356128349337/25000000000000) (901966036991/4000000000000) (11274575484813/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/65536) = (7453/32768) by norm_num] at h8
  have h9 := trig_dbl (7453/32768) (48712256417083/50000000000000) (24356128349337/25000000000000) (901966036991/4000000000000) (11274575484813/50000000000000) (18983071401949/20000000000000) (94915358107101/100000000000000) (8983071401949/10000000000000) (44915358107101/50000000000000) (8787360174681/20000000000000) (686512518981/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/32768) = (7453/16384) by norm_num] at h9
  have h10 := trig_dbl (7453/16384) (8983071401949/10000000000000) (44915358107101/50000000000000) (8787360174681/20000000000000) (686512518981/1562500000000) (80695571812513/100000000000000) (16139115151113/20000000000000) (30695571812513/50000000000000) (6139115151113/10000000000000) (39468741941901/50000000000000) (39468743212851/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/16384) = (7453/8192) by norm_num] at h10
  have h11 := trig_dbl (7453/8192) (30695571812513/50000000000000) (6139115151113/10000000000000) (39468741941901/50000000000000) (39468743212851/50000000000000) (7537745031177/20000000000000) (18844367419313/50000000000000) (-2462254968823/10000000000000) (-6155632580687/25000000000000) (96921248210173/100000000000000) (96921263781361/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7453/8192) = (7453/4096) by norm_num] at h11
  exact h11

theorem cs_12 : ((-18484099287707/50000000000000) ≤ Real.cos (7985/4096) ∧ Real.cos (7985/4096) ≤ (-1848408963363/5000000000000)) ∧ ((46457913106489/50000000000000) ≤ Real.sin (7985/4096) ∧ Real.sin (7985/4096) ≤ (18583168761859/20000000000000)) := by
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
  exact h11

theorem cs_13 : ((-22436180489739/50000000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2804521794043/6250000000000)) ∧ ((89367055208683/100000000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (1396360428189/1562500000000)) := by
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
  exact h12

theorem cs_14 : ((-1280308556799/3125000000000) ≤ Real.cos (8163/4096) ∧ Real.cos (8163/4096) ≤ (-20484926668039/50000000000000)) ∧ ((1824441595441/2000000000000) ≤ Real.sin (8163/4096) ∧ Real.sin (8163/4096) ≤ (91222099259167/100000000000000)) := by
  have h0 := trig_base (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (49999952653297/50000000000000) (19999981061323/20000000000000) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8388608) = (8163/4194304) by norm_num] at h1
  have h2 := trig_dbl (8163/4194304) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) (49999810613367/50000000000000) (99999621226819/100000000000000) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/4194304) = (8163/2097152) by norm_num] at h2
  have h3 := trig_dbl (8163/2097152) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) (49999242456337/50000000000000) (19999696982603/20000000000000) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/2097152) = (8163/1048576) by norm_num] at h3
  have h4 := trig_dbl (8163/1048576) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) (19998787948503/20000000000000) (2499848493597/2500000000000) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/1048576) = (8163/524288) by norm_num] at h4
  have h5 := trig_dbl (8163/524288) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) (12496970054891/12500000000000) (99975760444589/100000000000000) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/524288) = (8163/262144) by norm_num] at h5
  have h6 := trig_dbl (8163/262144) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) (24975766314691/25000000000000) (49951532640299/50000000000000) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/262144) = (8163/131072) by norm_num] at h6
  have h7 := trig_dbl (8163/131072) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) (49806318444409/50000000000000) (49806318487993/50000000000000) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/131072) = (8163/65536) by norm_num] at h7
  have h8 := trig_dbl (8163/65536) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) (24614137390617/25000000000000) (98456549908439/100000000000000) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/65536) = (8163/32768) by norm_num] at h8
  have h9 := trig_dbl (8163/32768) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) (23480371954999/25000000000000) (46960744580581/50000000000000) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/32768) = (8163/16384) by norm_num] at h9
  have h10 := trig_dbl (8163/16384) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) (38581941846441/50000000000000) (77163888405363/100000000000000) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/16384) = (8163/8192) by norm_num] at h10
  have h11 := trig_dbl (8163/8192) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) (1844691443201/6250000000000) (29515073331961/100000000000000) (-1280308556799/3125000000000) (-20484926668039/50000000000000) (1824441595441/2000000000000) (91222099259167/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8192) = (8163/4096) by norm_num] at h11
  exact h11

theorem cs_15 : ((112256636543/10000000000000) ≤ Real.cos (1597/1024) ∧ Real.cos (1597/1024) ≤ (280645401299/25000000000000)) ∧ ((49996845828781/50000000000000) ≤ Real.sin (1597/1024) ∧ Real.sin (1597/1024) ≤ (9999370126489/10000000000000)) := by
  have h0 := trig_base (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (6249996375651/6250000000000) (99999942010427/100000000000000) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2097152) = (1597/1048576) by norm_num] at h1
  have h2 := trig_dbl (1597/1048576) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) (49999884020899/50000000000000) (99999768041843/100000000000000) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/1048576) = (1597/524288) by norm_num] at h2
  have h3 := trig_dbl (1597/524288) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) (781242751323/781250000000) (3999962886781/4000000000000) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/524288) = (1597/262144) by norm_num] at h3
  have h4 := trig_dbl (1597/262144) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) (9999628871181/10000000000000) (19999257742507/20000000000000) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/262144) = (1597/131072) by norm_num] at h4
  have h5 := trig_dbl (1597/131072) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) (49992577699093/50000000000000) (99985155401087/100000000000000) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/131072) = (1597/65536) by norm_num] at h5
  have h6 := trig_dbl (1597/65536) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) (1561572350113/1562500000000) (99940630418833/100000000000000) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/65536) = (1597/32768) by norm_num] at h6
  have h7 := trig_dbl (1597/32768) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) (99762662618869/100000000000000) (99762662665219/100000000000000) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/32768) = (1597/16384) by norm_num] at h7
  have h8 := trig_dbl (1597/16384) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) (3962116145471/4000000000000) (6190806488831/6250000000000) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/16384) = (1597/8192) by norm_num] at h8
  have h9 := trig_dbl (1597/8192) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) (96247494207949/100000000000000) (96247494932053/100000000000000) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/8192) = (1597/4096) by norm_num] at h9
  have h10 := trig_dbl (1597/4096) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) (85553228820571/100000000000000) (85553231499611/100000000000000) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/4096) = (1597/2048) by norm_num] at h10
  have h11 := trig_dbl (1597/2048) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) (10112256636543/20000000000000) (25280645401299/50000000000000) (112256636543/10000000000000) (280645401299/25000000000000) (49996845828781/50000000000000) (9999370126489/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2048) = (1597/1024) by norm_num] at h11
  exact h11

theorem cs_16 : ((-658395524799/2000000000000) ≤ Real.cos (61/32) ∧ Real.cos (61/32) ≤ (-16459878076187/50000000000000)) ∧ ((18885218156301/20000000000000) ≤ Real.sin (61/32) ∧ Real.sin (61/32) ≤ (94426108332449/100000000000000)) := by
  have h0 := trig_base (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (49999956681863/50000000000000) (19999982672749/20000000000000) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/65536) = (61/32768) by norm_num] at h1
  have h2 := trig_dbl (61/32768) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) (24999913363801/25000000000000) (99999653455281/100000000000000) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/32768) = (61/16384) by norm_num] at h2
  have h3 := trig_dbl (61/16384) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) (99998613825619/100000000000000) (12499826728241/12500000000000) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/16384) = (61/8192) by norm_num] at h3
  have h4 := trig_dbl (61/8192) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) (19998891075867/20000000000000) (24998613845143/25000000000000) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/8192) = (61/4096) by norm_num] at h4
  have h5 := trig_dbl (61/4096) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) (24994455686763/25000000000000) (99977822752001/100000000000000) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/4096) = (61/2048) by norm_num] at h5
  have h6 := trig_dbl (61/2048) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) (99911310661429/100000000000000) (49955655340609/50000000000000) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/2048) = (61/1024) by norm_num] at h6
  have h7 := trig_dbl (61/1024) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) (99645557277667/100000000000000) (99645557356683/100000000000000) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/1024) = (61/512) by norm_num] at h7
  have h8 := trig_dbl (61/512) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) (24646813574101/25000000000000) (98587254610229/100000000000000) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/512) = (61/256) by norm_num] at h8
  have h9 := trig_dbl (61/256) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) (94428851202537/100000000000000) (94428852422369/100000000000000) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/256) = (61/128) by norm_num] at h9
  have h10 := trig_dbl (61/128) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) (39478456383543/50000000000000) (39478458551373/50000000000000) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/128) = (61/64) by norm_num] at h10
  have h11 := trig_dbl (61/64) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) (1341604475201/4000000000000) (33540121923813/100000000000000) (-658395524799/2000000000000) (-16459878076187/50000000000000) (18885218156301/20000000000000) (94426108332449/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/64) = (61/32) by norm_num] at h11
  exact h11

theorem cs_17 : ((-26219840365331/50000000000000) ≤ Real.cos (8695/4096) ∧ Real.cos (8695/4096) ≤ (-104879325597/200000000000)) ∧ ((1330428051177/1562500000000) ≤ Real.sin (8695/4096) ∧ Real.sin (8695/4096) ≤ (5321713423213/6250000000000)) := by
  have h0 := trig_base (8695/16777216) (24999996642551/25000000000000) (49999993285103/50000000000000) (51826236311/100000000000000) (51826236313/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8695/16777216) (24999996642551/25000000000000) (49999993285103/50000000000000) (51826236311/100000000000000) (51826236313/100000000000000) (99999973140409/100000000000000) (49999986570207/50000000000000) (49999973140409/50000000000000) (24999986570207/25000000000000) (103652458701/100000000000000) (51826229353/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/16777216) = (8695/8388608) by norm_num] at h1
  have h2 := trig_dbl (8695/8388608) (49999973140409/50000000000000) (24999986570207/25000000000000) (103652458701/100000000000000) (51826229353/50000000000000) (390624580319/390625000000) (19999978512337/20000000000000) (195312080319/195312500000) (9999978512337/10000000000000) (207304806039/100000000000000) (4146096121/2000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/8388608) = (8695/4194304) by norm_num] at h2
  have h3 := trig_dbl (8695/4194304) (195312080319/195312500000) (9999978512337/10000000000000) (207304806039/100000000000000) (4146096121/2000000000000) (99999570247117/100000000000000) (49999785123601/50000000000000) (49999570247117/50000000000000) (24999785123601/25000000000000) (207304360589/50000000000000) (414608721201/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/4194304) = (8695/2097152) by norm_num] at h3
  have h4 := trig_dbl (8695/2097152) (49999570247117/50000000000000) (24999785123601/25000000000000) (207304360589/50000000000000) (414608721201/100000000000000) (19999656199171/20000000000000) (24999570249049/25000000000000) (9999656199171/10000000000000) (12499570249049/12500000000000) (51825644699/6250000000000) (25912822351/3125000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/2097152) = (8695/1048576) by norm_num] at h4
  have h5 := trig_dbl (8695/1048576) (9999656199171/10000000000000) (12499570249049/12500000000000) (51825644699/6250000000000) (25912822351/3125000000000) (99993124101619/100000000000000) (99993124102983/100000000000000) (49993124101619/50000000000000) (49993124102983/50000000000000) (1658363613729/100000000000000) (1658363613837/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/1048576) = (8695/524288) by norm_num] at h5
  have h6 := trig_dbl (8695/524288) (49993124101619/50000000000000) (49993124102983/50000000000000) (1658363613729/100000000000000) (1658363613837/100000000000000) (19994499659519/20000000000000) (99972498303051/100000000000000) (9994499659519/10000000000000) (49972498303051/50000000000000) (331627111787/10000000000000) (3316271118177/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/524288) = (8695/262144) by norm_num] at h6
  have h7 := trig_dbl (8695/262144) (9994499659519/10000000000000) (49972498303051/50000000000000) (331627111787/10000000000000) (3316271118177/100000000000000) (799120187553/800000000000) (49945011732969/50000000000000) (399120187553/400000000000) (24945011732969/25000000000000) (1657223527921/25000000000000) (6628894113023/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/262144) = (8695/131072) by norm_num] at h7
  have h8 := trig_dbl (8695/131072) (399120187553/400000000000) (24945011732969/25000000000000) (1657223527921/25000000000000) (6628894113023/100000000000000) (99560577570213/100000000000000) (49780288828637/50000000000000) (49560577570213/50000000000000) (24780288828637/25000000000000) (13228627305621/100000000000000) (6614313657039/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/131072) = (8695/65536) by norm_num] at h8
  have h9 := trig_dbl (8695/65536) (49560577570213/50000000000000) (24780288828637/25000000000000) (13228627305621/100000000000000) (6614313657039/50000000000000) (98250033963723/100000000000000) (24562508577227/25000000000000) (48250033963723/50000000000000) (12062508577227/12500000000000) (13112368194553/50000000000000) (1311236822597/5000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/65536) = (8695/32768) by norm_num] at h9
  have h10 := trig_dbl (8695/32768) (48250033963723/50000000000000) (12062508577227/12500000000000) (13112368194553/50000000000000) (1311236822597/5000000000000) (5820164443751/6250000000000) (5820164527027/6250000000000) (2695164443751/3125000000000) (2695164527027/3125000000000) (50613776858561/100000000000000) (6326722167741/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/32768) = (8695/16384) by norm_num] at h10
  have h11 := trig_dbl (8695/16384) (2695164443751/3125000000000) (2695164527027/3125000000000) (50613776858561/100000000000000) (6326722167741/12500000000000) (37191226259761/50000000000000) (37191228558053/50000000000000) (12191226259761/25000000000000) (12191228558053/25000000000000) (8730396912201/10000000000000) (87303972653317/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/16384) = (8695/8192) by norm_num] at h11
  have h12 := trig_dbl (8695/8192) (12191226259761/25000000000000) (12191228558053/25000000000000) (8730396912201/10000000000000) (87303972653317/100000000000000) (23780159634669/100000000000000) (95120674403/400000000000) (-26219840365331/50000000000000) (-104879325597/200000000000) (1330428051177/1562500000000) (5321713423213/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8695/8192) = (8695/4096) by norm_num] at h12
  exact h12

theorem cs_18 : ((-3725833293573/6250000000000) ≤ Real.cos (4525/2048) ∧ Real.cos (4525/2048) ≤ (-1192266328729/2000000000000)) ∧ ((1605770805511/2000000000000) ≤ Real.sin (4525/2048) ∧ Real.sin (4525/2048) ≤ (40144279856581/50000000000000)) := by
  have h0 := trig_base (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4525/8388608) (12499998181399/12500000000000) (49999992725597/50000000000000) (10788440181/20000000000000) (53942200907/100000000000000) (49999985451193/50000000000000) (99999970902391/100000000000000) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8388608) = (4525/4194304) by norm_num] at h1
  have h2 := trig_dbl (4525/4194304) (24999985451193/25000000000000) (49999970902391/50000000000000) (53942193057/50000000000000) (107884386119/100000000000000) (99999883609577/100000000000000) (49999941804799/50000000000000) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/4194304) = (4525/2097152) by norm_num] at h2
  have h3 := trig_dbl (4525/2097152) (49999883609577/50000000000000) (24999941804799/25000000000000) (10788432333/5000000000000) (215768646671/100000000000000) (99999534438849/100000000000000) (49999767219467/50000000000000) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/2097152) = (4525/1048576) by norm_num] at h3
  have h4 := trig_dbl (4525/1048576) (49999534438849/50000000000000) (24999767219467/25000000000000) (431536288783/100000000000000) (431536288807/100000000000000) (19999627552813/20000000000000) (49999068882203/50000000000000) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/1048576) = (4525/524288) by norm_num] at h4
  have h5 := trig_dbl (4525/524288) (9999627552813/10000000000000) (24999068882203/25000000000000) (107883067663/12500000000000) (172612908271/20000000000000) (3124767224843/3125000000000) (99992551196341/100000000000000) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/524288) = (4525/262144) by norm_num] at h5
  have h6 := trig_dbl (4525/262144) (1562267224843/1562500000000) (49992551196341/50000000000000) (345212958683/20000000000000) (172606479353/10000000000000) (99970206999291/100000000000000) (6248137937797/6250000000000) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/262144) = (4525/131072) by norm_num] at h6
  have h7 := trig_dbl (4525/131072) (49970206999291/50000000000000) (3123137937797/3125000000000) (138064612081/4000000000000) (3451615302351/100000000000000) (99880863502079/100000000000000) (99880863523911/100000000000000) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/131072) = (4525/65536) by norm_num] at h7
  have h8 := trig_dbl (4525/65536) (49880863502079/50000000000000) (49880863523911/50000000000000) (1724779311241/25000000000000) (689911724637/10000000000000) (99524021748521/100000000000000) (49762010917821/50000000000000) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/65536) = (4525/32768) by norm_num] at h8
  have h9 := trig_dbl (4525/32768) (49524021748521/50000000000000) (24762010917821/25000000000000) (2753071404647/20000000000000) (6882678516033/50000000000000) (98105149205919/100000000000000) (49052574775543/50000000000000) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/32768) = (4525/16384) by norm_num] at h9
  have h10 := trig_dbl (4525/16384) (48105149205919/50000000000000) (24052574775543/25000000000000) (27268633623793/100000000000000) (13634316844629/50000000000000) (92564215204949/100000000000000) (46282108266647/50000000000000) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/16384) = (4525/8192) by norm_num] at h10
  have h11 := trig_dbl (4525/8192) (42564215204949/50000000000000) (21282108266647/25000000000000) (13117616891141/25000000000000) (26235234033511/50000000000000) (4529281040033/6250000000000) (36234250581863/50000000000000) (1404281040033/3125000000000) (11234250581863/25000000000000) (17866914186579/20000000000000) (89334574576321/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/8192) = (4525/4096) by norm_num] at h11
  have h12 := trig_dbl (4525/4096) (1404281040033/3125000000000) (11234250581863/25000000000000) (17866914186579/20000000000000) (89334574576321/100000000000000) (2524166706427/12500000000000) (807733671271/4000000000000) (-3725833293573/6250000000000) (-1192266328729/2000000000000) (1605770805511/2000000000000) (40144279856581/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4525/4096) = (4525/2048) by norm_num] at h12
  exact h12

theorem cs_19 : ((-1617451359113/2500000000000) ≤ Real.cos (2329/1024) ∧ Real.cos (2329/1024) ≤ (-32349019682649/50000000000000)) ∧ ((38125323657473/50000000000000) ≤ Real.sin (2329/1024) ∧ Real.sin (2329/1024) ≤ (4765666665031/6250000000000)) := by
  have h0 := trig_base (2329/4194304) (99999984583379/100000000000000) (99999984583381/100000000000000) (27763842109/50000000000000) (2776384211/5000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2329/4194304) (99999984583379/100000000000000) (99999984583381/100000000000000) (27763842109/50000000000000) (2776384211/5000000000000) (2499999229169/2500000000000) (19999993833353/20000000000000) (1249999229169/1250000000000) (9999993833353/10000000000000) (22211070263/20000000000000) (2776383783/2500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/4194304) = (2329/2097152) by norm_num] at h1
  have h2 := trig_dbl (2329/2097152) (1249999229169/1250000000000) (9999993833353/10000000000000) (22211070263/20000000000000) (2776383783/2500000000000) (49999938333539/50000000000000) (99999876667099/100000000000000) (24999938333539/25000000000000) (49999876667099/50000000000000) (111055282831/50000000000000) (222110565673/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/2097152) = (2329/1048576) by norm_num] at h2
  have h3 := trig_dbl (2329/1048576) (24999938333539/25000000000000) (49999876667099/50000000000000) (111055282831/50000000000000) (222110565673/100000000000000) (2499987666723/2500000000000) (19999901333801/20000000000000) (1249987666723/1250000000000) (9999901333801/10000000000000) (222110017791/50000000000000) (88844007121/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/1048576) = (2329/524288) by norm_num] at h3
  have h4 := trig_dbl (2329/524288) (1249987666723/1250000000000) (9999901333801/10000000000000) (222110017791/50000000000000) (88844007121/20000000000000) (19999605337083/20000000000000) (24999506671439/25000000000000) (9999605337083/10000000000000) (12499506671439/12500000000000) (444215652631/50000000000000) (88843130531/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/524288) = (2329/262144) by norm_num] at h4
  have h5 := trig_dbl (2329/262144) (9999605337083/10000000000000) (12499506671439/12500000000000) (444215652631/50000000000000) (88843130531/10000000000000) (49996053448709/50000000000000) (99992106898783/100000000000000) (24996053448709/25000000000000) (49992106898783/50000000000000) (355358496869/20000000000000) (355358496891/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/262144) = (2329/131072) by norm_num] at h5
  have h6 := trig_dbl (2329/131072) (24996053448709/25000000000000) (49992106898783/50000000000000) (355358496869/20000000000000) (355358496891/20000000000000) (49984215040857/50000000000000) (49984215043587/50000000000000) (24984215040857/25000000000000) (24984215043587/25000000000000) (888255998119/25000000000000) (1776511996397/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/131072) = (2329/65536) by norm_num] at h6
  have h7 := trig_dbl (2329/65536) (24984215040857/25000000000000) (24984215043587/25000000000000) (888255998119/25000000000000) (1776511996397/50000000000000) (19974752038649/20000000000000) (3121055006721/3125000000000) (9974752038649/10000000000000) (1558555006721/1562500000000) (7101561237867/100000000000000) (88769515491/1250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/65536) = (2329/32768) by norm_num] at h7
  have h8 := trig_dbl (2329/32768) (9974752038649/10000000000000) (1558555006721/1562500000000) (7101561237867/100000000000000) (88769515491/1250000000000) (24873919558133/25000000000000) (4974783915981/5000000000000) (12373919558133/12500000000000) (2474783915981/2500000000000) (14167262487/100000000000) (14167262496021/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/32768) = (2329/16384) by norm_num] at h8
  have h9 := trig_dbl (2329/16384) (12373919558133/12500000000000) (2474783915981/2500000000000) (14167262487/100000000000) (14167262496021/100000000000000) (97992886547933/100000000000000) (97992886892773/100000000000000) (47992886547933/50000000000000) (47992886892773/50000000000000) (14024365309847/50000000000000) (28048730686907/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/16384) = (2329/8192) by norm_num] at h9
  have h10 := trig_dbl (2329/8192) (47992886547933/50000000000000) (47992886892773/50000000000000) (14024365309847/50000000000000) (28048730686907/100000000000000) (9213268636811/10000000000000) (92132687692101/100000000000000) (4213268636811/5000000000000) (42132687692101/50000000000000) (2692279092889/5000000000000) (6730697796713/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/8192) = (2329/4096) by norm_num] at h10
  have h11 := trig_dbl (2329/4096) (4213268636811/5000000000000) (42132687692101/50000000000000) (2692279092889/5000000000000) (6730697796713/12500000000000) (3550326521187/5000000000000) (14201306977281/20000000000000) (1050326521187/2500000000000) (4201306977281/10000000000000) (90746360508889/100000000000000) (90746364230023/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/4096) = (2329/2048) by norm_num] at h11
  have h12 := trig_dbl (2329/2048) (1050326521187/2500000000000) (4201306977281/10000000000000) (90746360508889/100000000000000) (90746364230023/100000000000000) (882548640887/5000000000000) (17650980317351/100000000000000) (-1617451359113/2500000000000) (-32349019682649/50000000000000) (38125323657473/50000000000000) (4765666665031/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2329/2048) = (2329/1024) by norm_num] at h12
  exact h12

theorem cs_20 : ((-16982911385081/25000000000000) ≤ Real.cos (9493/4096) ∧ Real.cos (9493/4096) ≤ (-16982907843389/25000000000000)) ∧ ((9173067605193/12500000000000) ≤ Real.sin (9493/4096) ∧ Real.sin (9493/4096) ≤ (36692280036009/50000000000000)) := by
  have h0 := trig_base (9493/16777216) (19999996798399/20000000000000) (99999983991997/100000000000000) (11316537253/20000000000000) (56582686267/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9493/16777216) (19999996798399/20000000000000) (99999983991997/100000000000000) (11316537253/20000000000000) (56582686267/100000000000000) (12499995997999/12500000000000) (99999967983997/100000000000000) (6249995997999/6250000000000) (49999967983997/50000000000000) (56582677207/50000000000000) (113165354419/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/16777216) = (9493/8388608) by norm_num] at h1
  have h2 := trig_dbl (9493/8388608) (6249995997999/6250000000000) (49999967983997/50000000000000) (56582677207/50000000000000) (113165354419/100000000000000) (99999871936009/100000000000000) (9999987193603/10000000000000) (49999871936009/50000000000000) (4999987193603/5000000000000) (226330563903/100000000000000) (113165281957/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/8388608) = (9493/4194304) by norm_num] at h2
  have h3 := trig_dbl (9493/4194304) (49999871936009/50000000000000) (4999987193603/5000000000000) (226330563903/100000000000000) (113165281957/50000000000000) (24999871936173/25000000000000) (99999487744777/100000000000000) (12499871936173/12500000000000) (49999487744777/50000000000000) (226329984207/50000000000000) (452659968437/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/4194304) = (9493/2097152) by norm_num] at h3
  have h4 := trig_dbl (9493/2097152) (12499871936173/12500000000000) (49999487744777/50000000000000) (226329984207/50000000000000) (452659968437/100000000000000) (6249871936829/6250000000000) (19999590197921/20000000000000) (3124871936829/3125000000000) (9999590197921/10000000000000) (905310661729/100000000000000) (905310661777/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/2097152) = (9493/1048576) by norm_num] at h4
  have h5 := trig_dbl (9493/1048576) (3124871936829/3125000000000) (9999590197921/10000000000000) (905310661729/100000000000000) (905310661777/100000000000000) (99991804124993/100000000000000) (49995902063179/50000000000000) (49991804124993/50000000000000) (24995902063179/25000000000000) (1810547123807/100000000000000) (452636780979/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/1048576) = (9493/524288) by norm_num] at h5
  have h6 := trig_dbl (9493/524288) (49991804124993/50000000000000) (24995902063179/25000000000000) (1810547123807/100000000000000) (452636780979/25000000000000) (49983609593433/50000000000000) (49983609596163/50000000000000) (24983609593433/25000000000000) (24983609596163/25000000000000) (3620500686897/100000000000000) (1810250343607/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/524288) = (9493/262144) by norm_num] at h6
  have h7 := trig_dbl (9493/262144) (24983609593433/25000000000000) (24983609596163/25000000000000) (3620500686897/100000000000000) (1810250343607/50000000000000) (24967229932683/25000000000000) (99868919752559/100000000000000) (12467229932683/12500000000000) (49868919752559/50000000000000) (1447250811107/20000000000000) (2826661741/39062500000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/262144) = (9493/131072) by norm_num] at h7
  have h8 := trig_dbl (9493/131072) (12467229932683/12500000000000) (49868919752559/50000000000000) (1447250811107/20000000000000) (2826661741/39062500000) (99476366204407/100000000000000) (99476366291487/100000000000000) (49476366204407/50000000000000) (49476366291487/50000000000000) (7217283452933/50000000000000) (14434566915027/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/131072) = (9493/65536) by norm_num] at h8
  have h9 := trig_dbl (9493/65536) (49476366204407/50000000000000) (49476366291487/50000000000000) (7217283452933/50000000000000) (14434566915027/100000000000000) (97916432511703/100000000000000) (12239554107047/12500000000000) (47916432511703/50000000000000) (5989554107047/6250000000000) (5713359345893/20000000000000) (228534374383/800000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/65536) = (9493/32768) by norm_num] at h9
  have h10 := trig_dbl (9493/32768) (47916432511703/50000000000000) (5989554107047/6250000000000) (5713359345893/20000000000000) (228534374383/800000000000) (91839380185943/100000000000000) (5739961344199/6250000000000) (41839380185943/50000000000000) (2614961344199/3125000000000) (54752759502517/100000000000000) (10950552005497/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/32768) = (9493/16384) by norm_num] at h10
  have h11 := trig_dbl (9493/16384) (41839380185943/50000000000000) (2614961344199/3125000000000) (54752759502517/100000000000000) (10950552005497/20000000000000) (14004269874751/20000000000000) (17505338449037/25000000000000) (4004269874751/10000000000000) (5005338449037/12500000000000) (22908215210553/25000000000000) (1832657292289/2000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/16384) = (9493/8192) by norm_num] at h11
  have h12 := trig_dbl (9493/8192) (4004269874751/10000000000000) (5005338449037/12500000000000) (22908215210553/25000000000000) (1832657292289/2000000000000) (8017088614919/50000000000000) (8017092156611/50000000000000) (-16982911385081/25000000000000) (-16982907843389/25000000000000) (9173067605193/12500000000000) (36692280036009/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9493/8192) = (9493/4096) by norm_num] at h12
  exact h12

theorem cs_21 : ((-1658486632741/2500000000000) ≤ Real.cos (9405/4096) ∧ Real.cos (9405/4096) ≤ (-33169725363431/50000000000000)) ∧ ((14965393162051/20000000000000) ≤ Real.sin (9405/4096) ∧ Real.sin (9405/4096) ≤ (18706746273591/25000000000000)) := by
  have h0 := trig_base (9405/16777216) (6249999017963/6250000000000) (9999998428741/10000000000000) (28029082737/50000000000000) (14014541369/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9405/16777216) (6249999017963/6250000000000) (9999998428741/10000000000000) (28029082737/50000000000000) (14014541369/25000000000000) (49999984287409/50000000000000) (99999968574823/100000000000000) (24999984287409/25000000000000) (49999968574823/50000000000000) (112116313331/100000000000000) (14014539167/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/16777216) = (9405/8388608) by norm_num] at h1
  have h2 := trig_dbl (9405/8388608) (24999984287409/25000000000000) (49999968574823/50000000000000) (112116313331/100000000000000) (14014539167/12500000000000) (99999874299311/100000000000000) (24999968574833/25000000000000) (49999874299311/50000000000000) (12499968574833/12500000000000) (22423248573/10000000000000) (112116242871/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/8388608) = (9405/4194304) by norm_num] at h2
  have h3 := trig_dbl (9405/4194304) (49999874299311/50000000000000) (12499968574833/12500000000000) (22423248573/10000000000000) (112116242871/50000000000000) (24999874299469/25000000000000) (99999497197961/100000000000000) (12499874299469/12500000000000) (49999497197961/50000000000000) (112115961003/25000000000000) (224231922019/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/4194304) = (9405/2097152) by norm_num] at h3
  have h4 := trig_dbl (9405/2097152) (12499874299469/12500000000000) (49999497197961/50000000000000) (112115961003/25000000000000) (224231922019/50000000000000) (6249874300101/6250000000000) (99997988801957/100000000000000) (3124874300101/3125000000000) (49997988801957/50000000000000) (896918668481/100000000000000) (179383733707/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/2097152) = (9405/1048576) by norm_num] at h4
  have h5 := trig_dbl (9405/1048576) (3124874300101/3125000000000) (49997988801957/50000000000000) (896918668481/100000000000000) (179383733707/20000000000000) (4999597768413/5000000000000) (799935642957/800000000000) (2499597768413/2500000000000) (399935642957/400000000000) (896882590853/50000000000000) (448441295457/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/1048576) = (9405/524288) by norm_num] at h5
  have h6 := trig_dbl (9405/524288) (2499597768413/2500000000000) (399935642957/400000000000) (896882590853/50000000000000) (448441295457/25000000000000) (99967824061683/100000000000000) (12495978008393/12500000000000) (49967824061683/50000000000000) (6245978008393/6250000000000) (3586953156199/100000000000000) (1793476578271/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/524288) = (9405/262144) by norm_num] at h6
  have h7 := trig_dbl (9405/262144) (49967824061683/50000000000000) (6245978008393/6250000000000) (3586953156199/100000000000000) (1793476578271/50000000000000) (24967834414593/25000000000000) (99871337680203/100000000000000) (12467834414593/12500000000000) (49871337680203/50000000000000) (3584644884529/50000000000000) (224040305329/3125000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/262144) = (9405/131072) by norm_num] at h7
  have h8 := trig_dbl (9405/131072) (12467834414593/12500000000000) (49871337680203/50000000000000) (3584644884529/50000000000000) (224040305329/3125000000000) (49743006396707/50000000000000) (49743006440257/50000000000000) (24743006396707/25000000000000) (24743006440257/25000000000000) (1787710354217/12500000000000) (1430168284293/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/131072) = (9405/65536) by norm_num] at h8
  have h9 := trig_dbl (9405/65536) (24743006396707/25000000000000) (24743006440257/25000000000000) (1787710354217/12500000000000) (1430168284293/10000000000000) (97954618487597/100000000000000) (3061081838513/3125000000000) (47954618487597/50000000000000) (1498581838513/1562500000000) (884666574597/3125000000000) (28309330455131/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/65536) = (9405/32768) by norm_num] at h9
  have h10 := trig_dbl (9405/32768) (47954618487597/50000000000000) (1498581838513/1562500000000) (884666574597/3125000000000) (28309330455131/100000000000000) (91985817371639/100000000000000) (91985818694493/100000000000000) (41985817371639/50000000000000) (41985818694493/50000000000000) (13575631383529/25000000000000) (54302526055069/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/32768) = (9405/16384) by norm_num] at h10
  have h11 := trig_dbl (9405/16384) (41985817371639/50000000000000) (41985818694493/50000000000000) (13575631383529/25000000000000) (54302526055069/100000000000000) (8814044301823/12500000000000) (35256179428937/50000000000000) (2564044301823/6250000000000) (10256179428937/25000000000000) (45598718397883/50000000000000) (18239488108809/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/16384) = (9405/8192) by norm_num] at h11
  have h12 := trig_dbl (9405/8192) (2564044301823/6250000000000) (10256179428937/25000000000000) (45598718397883/50000000000000) (18239488108809/20000000000000) (841513367259/5000000000000) (16830274636569/100000000000000) (-1658486632741/2500000000000) (-33169725363431/50000000000000) (14965393162051/20000000000000) (18706746273591/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9405/8192) = (9405/4096) by norm_num] at h12
  exact h12

theorem cs_22 : ((-17763895023641/25000000000000) ≤ Real.cos (9671/4096) ∧ Real.cos (9671/4096) ≤ (-1421111335219/2000000000000)) ∧ ((4397755105557/6250000000000) ≤ Real.sin (9671/4096) ∧ Real.sin (9671/4096) ≤ (70364100804477/100000000000000)) := by
  have h0 := trig_base (9671/16777216) (49999991693023/50000000000000) (1562499740407/1562500000000) (57643648769/100000000000000) (57643648771/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9671/16777216) (49999991693023/50000000000000) (1562499740407/1562500000000) (57643648769/100000000000000) (57643648771/100000000000000) (49999983386047/50000000000000) (99999966772099/100000000000000) (24999983386047/25000000000000) (49999966772099/50000000000000) (7205454899/6250000000000) (115287278389/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/16777216) = (9671/8388608) by norm_num] at h1
  have h2 := trig_dbl (9671/8388608) (24999983386047/25000000000000) (49999966772099/50000000000000) (7205454899/6250000000000) (115287278389/100000000000000) (4999993354421/5000000000000) (99999867088441/100000000000000) (2499993354421/2500000000000) (49999867088441/50000000000000) (230574403537/100000000000000) (57643600887/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/8388608) = (9671/4194304) by norm_num] at h2
  have h3 := trig_dbl (9671/4194304) (2499993354421/2500000000000) (49999867088441/50000000000000) (230574403537/100000000000000) (57643600887/25000000000000) (49999734177193/50000000000000) (99999468354471/100000000000000) (24999734177193/25000000000000) (49999468354471/50000000000000) (461147581233/100000000000000) (57643447657/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/4194304) = (9671/2097152) by norm_num] at h3
  have h4 := trig_dbl (9671/2097152) (24999734177193/25000000000000) (49999468354471/50000000000000) (461147581233/100000000000000) (57643447657/12500000000000) (99997873428849/100000000000000) (9999787342919/10000000000000) (49997873428849/50000000000000) (4999787342919/5000000000000) (461142677891/50000000000000) (922285355831/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/2097152) = (9671/1048576) by norm_num] at h4
  have h5 := trig_dbl (9671/1048576) (49997873428849/50000000000000) (4999787342919/5000000000000) (461142677891/50000000000000) (922285355831/100000000000000) (3124734184259/3125000000000) (99991493897653/100000000000000) (1562234184259/1562500000000) (49991493897653/50000000000000) (922246129673/50000000000000) (922246129729/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/1048576) = (9671/524288) by norm_num] at h5
  have h6 := trig_dbl (9671/524288) (1562234184259/1562500000000) (49991493897653/50000000000000) (922246129673/50000000000000) (922246129729/50000000000000) (12495747309913/12500000000000) (24991494621191/25000000000000) (6245747309913/6250000000000) (12491494621191/12500000000000) (3688356940993/100000000000000) (3688356941319/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/524288) = (9671/262144) by norm_num] at h6
  have h7 := trig_dbl (9671/262144) (6245747309913/6250000000000) (12491494621191/12500000000000) (3688356940993/100000000000000) (3688356941319/100000000000000) (9986396021577/10000000000000) (24965990059399/25000000000000) (4986396021577/5000000000000) (12465990059399/12500000000000) (1474338908301/20000000000000) (1842923635741/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/262144) = (9671/131072) by norm_num] at h7
  have h8 := trig_dbl (9671/131072) (4986396021577/5000000000000) (12465990059399/12500000000000) (1474338908301/20000000000000) (1842923635741/25000000000000) (19891316227199/20000000000000) (99456581223063/100000000000000) (9891316227199/10000000000000) (49456581223063/50000000000000) (918954708351/6250000000000) (14703275342963/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/131072) = (9671/65536) by norm_num] at h8
  have h9 := trig_dbl (9671/65536) (9891316227199/10000000000000) (49456581223063/50000000000000) (918954708351/6250000000000) (14703275342963/100000000000000) (1956762734129/2000000000000) (48919068525469/50000000000000) (956762734129/1000000000000) (23919068525469/25000000000000) (14543474590037/50000000000000) (29086949249773/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/65536) = (9671/32768) by norm_num] at h9
  have h10 := trig_dbl (9671/32768) (956762734129/1000000000000) (23919068525469/25000000000000) (14543474590037/50000000000000) (29086949249773/100000000000000) (91539492941799/100000000000000) (45769747130087/50000000000000) (41539492941799/50000000000000) (20769747130087/25000000000000) (55658618049997/100000000000000) (55658618584173/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/32768) = (9671/16384) by norm_num] at h10
  have h11 := trig_dbl (9671/16384) (41539492941799/50000000000000) (20769747130087/25000000000000) (55658618049997/100000000000000) (55658618584173/100000000000000) (6902117895447/10000000000000) (34510591667821/50000000000000) (1902117895447/5000000000000) (9510591667821/25000000000000) (3699249234621/4000000000000) (92481234688259/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/16384) = (9671/8192) by norm_num] at h11
  have h12 := trig_dbl (9671/8192) (1902117895447/5000000000000) (9510591667821/25000000000000) (3699249234621/4000000000000) (92481234688259/100000000000000) (7236104976359/50000000000000) (578888664781/4000000000000) (-17763895023641/25000000000000) (-1421111335219/2000000000000) (4397755105557/6250000000000) (70364100804477/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9671/8192) = (9671/4096) by norm_num] at h12
  exact h12

theorem cs_23 : ((-37014468842833/50000000000000) ≤ Real.cos (1231/512) ∧ Real.cos (1231/512) ≤ (-9253615646917/12500000000000)) ∧ ((13445766388317/20000000000000) ≤ Real.sin (1231/512) ∧ Real.sin (1231/512) ≤ (13445770184843/20000000000000)) := by
  have h0 := trig_base (1231/2097152) (99999982772339/100000000000000) (99999982772341/100000000000000) (58698650803/100000000000000) (11739730161/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1231/2097152) (99999982772339/100000000000000) (99999982772341/100000000000000) (58698650803/100000000000000) (11739730161/20000000000000) (2499999138617/2500000000000) (19999993108937/20000000000000) (1249999138617/1250000000000) (9999993108937/10000000000000) (117397281381/100000000000000) (58698640693/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/2097152) = (1231/1048576) by norm_num] at h1
  have h2 := trig_dbl (1231/1048576) (1249999138617/1250000000000) (9999993108937/10000000000000) (117397281381/100000000000000) (58698640693/50000000000000) (99999862178767/100000000000000) (24999965544697/25000000000000) (49999862178767/50000000000000) (12499965544697/12500000000000) (234794400963/100000000000000) (117397200487/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/1048576) = (1231/524288) by norm_num] at h2
  have h3 := trig_dbl (1231/524288) (49999862178767/50000000000000) (12499965544697/12500000000000) (234794400963/100000000000000) (117397200487/50000000000000) (99999448715827/100000000000000) (12499931089489/12500000000000) (49999448715827/50000000000000) (6249931089489/6250000000000) (469587507539/100000000000000) (469587507563/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/524288) = (1231/262144) by norm_num] at h3
  have h4 := trig_dbl (1231/262144) (49999448715827/50000000000000) (6249931089489/6250000000000) (469587507539/100000000000000) (469587507563/100000000000000) (12499724359433/12500000000000) (19999558975161/20000000000000) (6249724359433/6250000000000) (9999558975161/10000000000000) (939164660031/100000000000000) (469582330041/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/262144) = (1231/131072) by norm_num] at h4
  have h5 := trig_dbl (1231/131072) (6249724359433/6250000000000) (9999558975161/10000000000000) (939164660031/100000000000000) (469582330041/50000000000000) (49995589848179/50000000000000) (99991179697723/100000000000000) (24995589848179/25000000000000) (49991179697723/50000000000000) (93912324053/5000000000000) (234780810147/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/131072) = (1231/65536) by norm_num] at h5
  have h6 := trig_dbl (1231/65536) (24995589848179/25000000000000) (49991179697723/50000000000000) (93912324053/5000000000000) (234780810147/12500000000000) (49982360948671/50000000000000) (49982360951401/50000000000000) (24982360948671/25000000000000) (24982360951401/25000000000000) (938957573487/25000000000000) (938957573571/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/65536) = (1231/32768) by norm_num] at h6
  have h7 := trig_dbl (1231/32768) (24982360948671/25000000000000) (24982360951401/25000000000000) (938957573487/25000000000000) (938957573571/25000000000000) (99858937371149/100000000000000) (49929468696487/50000000000000) (49858937371149/50000000000000) (24929468696487/25000000000000) (1876590161307/25000000000000) (7506360646721/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/32768) = (1231/16384) by norm_num] at h7
  have h8 := trig_dbl (1231/16384) (49858937371149/50000000000000) (24929468696487/25000000000000) (1876590161307/25000000000000) (7506360646721/100000000000000) (49718272715603/50000000000000) (99436545518261/100000000000000) (24718272715603/25000000000000) (49436545518261/50000000000000) (14970366611827/100000000000000) (7485183310679/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/16384) = (1231/8192) by norm_num] at h8
  have h9 := trig_dbl (1231/8192) (24718272715603/25000000000000) (49436545518261/50000000000000) (14970366611827/100000000000000) (7485183310679/50000000000000) (97758880966867/100000000000000) (24439720327791/25000000000000) (47758880966867/50000000000000) (11939720327791/12500000000000) (5920665673019/20000000000000) (29603328436073/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/8192) = (1231/4096) by norm_num] at h9
  have h10 := trig_dbl (1231/4096) (47758880966867/50000000000000) (11939720327791/12500000000000) (5920665673019/20000000000000) (29603328436073/100000000000000) (45618214224147/50000000000000) (45618214881877/50000000000000) (20618214224147/25000000000000) (20618214881877/25000000000000) (11310574684893/20000000000000) (56552873967753/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/4096) = (1231/2048) by norm_num] at h10
  have h11 := trig_dbl (1231/2048) (20618214224147/25000000000000) (20618214881877/25000000000000) (11310574684893/20000000000000) (56552873967753/100000000000000) (1360354424937/2000000000000) (68017725586441/100000000000000) (360354424937/1000000000000) (18017725586441/50000000000000) (18656308148107/20000000000000) (23320386153097/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/2048) = (1231/1024) by norm_num] at h11
  have h12 := trig_dbl (1231/1024) (360354424937/1000000000000) (18017725586441/50000000000000) (18656308148107/20000000000000) (23320386153097/25000000000000) (12985531157167/100000000000000) (3246384353083/25000000000000) (-37014468842833/50000000000000) (-9253615646917/12500000000000) (13445766388317/20000000000000) (13445770184843/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1231/1024) = (1231/512) by norm_num] at h12
  exact h12

theorem cs_24 : ((-36283797621719/50000000000000) ≤ Real.cos (305/128) ∧ Real.cos (305/128) ≤ (-36283791162057/50000000000000)) ∧ ((68803659251327/100000000000000) ≤ Real.sin (305/128) ∧ Real.sin (305/128) ≤ (34401839152021/50000000000000)) := by
  have h0 := trig_base (305/524288) (1999999661577/2000000000000) (24999995769713/25000000000000) (29087065009/50000000000000) (58174130021/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (305/524288) (1999999661577/2000000000000) (24999995769713/25000000000000) (29087065009/50000000000000) (58174130021/100000000000000) (49999983078851/50000000000000) (99999966157707/100000000000000) (24999983078851/25000000000000) (49999966157707/50000000000000) (29087060087/25000000000000) (23269648071/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/524288) = (305/262144) by norm_num] at h1
  have h2 := trig_dbl (305/262144) (24999983078851/25000000000000) (49999966157707/50000000000000) (29087060087/25000000000000) (23269648071/20000000000000) (99999864630853/100000000000000) (49999932315437/50000000000000) (49999864630853/50000000000000) (24999932315437/25000000000000) (58174080799/25000000000000) (232696323211/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/262144) = (305/131072) by norm_num] at h2
  have h3 := trig_dbl (305/131072) (49999864630853/50000000000000) (24999932315437/25000000000000) (58174080799/25000000000000) (232696323211/100000000000000) (6249966157759/6250000000000) (99999458524229/100000000000000) (3124966157759/3125000000000) (49999458524229/50000000000000) (93078277279/20000000000000) (465391386427/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/131072) = (305/65536) by norm_num] at h3
  have h4 := trig_dbl (305/65536) (3124966157759/3125000000000) (49999458524229/50000000000000) (93078277279/20000000000000) (465391386427/100000000000000) (99997834108303/100000000000000) (24999458527161/25000000000000) (49997834108303/50000000000000) (12499458527161/12500000000000) (465386346431/50000000000000) (14543323327/1562500000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/65536) = (305/32768) by norm_num] at h4
  have h5 := trig_dbl (305/32768) (49997834108303/50000000000000) (12499458527161/12500000000000) (465386346431/50000000000000) (14543323327/1562500000000) (19998267324171/20000000000000) (4999566831111/5000000000000) (9998267324171/10000000000000) (2499566831111/2500000000000) (186146474761/10000000000000) (372292949551/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/32768) = (305/16384) by norm_num] at h5
  have h6 := trig_dbl (305/16384) (9998267324171/10000000000000) (2499566831111/2500000000000) (186146474761/10000000000000) (372292949551/20000000000000) (19993069897117/20000000000000) (19993069898209/20000000000000) (9993069897117/10000000000000) (9993069898209/10000000000000) (148891377289/4000000000000) (3722284432617/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/16384) = (305/8192) by norm_num] at h6
  have h7 := trig_dbl (305/8192) (9993069897117/10000000000000) (9993069898209/10000000000000) (148891377289/4000000000000) (3722284432617/100000000000000) (19972289193733/20000000000000) (99861445990491/100000000000000) (9972289193733/10000000000000) (49861445990491/50000000000000) (3719704850817/50000000000000) (116240776613/1562500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/8192) = (305/4096) by norm_num] at h7
  have h8 := trig_dbl (305/4096) (9972289193733/10000000000000) (49861445990491/50000000000000) (3719704850817/50000000000000) (116240776613/1562500000000) (99446551763443/100000000000000) (99446551850507/100000000000000) (49446551763443/50000000000000) (49446551850507/50000000000000) (14837588995071/100000000000000) (7418794502377/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/4096) = (305/2048) by norm_num] at h8
  have h9 := trig_dbl (305/2048) (49446551763443/50000000000000) (49446551850507/50000000000000) (14837588995071/100000000000000) (7418794502377/50000000000000) (97798459251793/100000000000000) (24449614899049/25000000000000) (47798459251793/50000000000000) (11949614899049/12500000000000) (14673352245789/50000000000000) (7336676140601/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/2048) = (305/1024) by norm_num] at h9
  have h10 := trig_dbl (305/1024) (47798459251793/50000000000000) (11949614899049/12500000000000) (14673352245789/50000000000000) (7336676140601/25000000000000) (22846927068453/25000000000000) (5711731849423/6250000000000) (10346927068453/12500000000000) (2586731849423/3125000000000) (14027272588151/25000000000000) (56109090892303/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/1024) = (305/512) by norm_num] at h10
  have h11 := trig_dbl (305/512) (10346927068453/12500000000000) (2586731849423/3125000000000) (14027272588151/25000000000000) (56109090892303/100000000000000) (34258847923163/50000000000000) (6851770020679/10000000000000) (9258847923163/25000000000000) (1851770020679/5000000000000) (92889066520901/100000000000000) (46444535185053/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/512) = (305/256) by norm_num] at h11
  have h12 := trig_dbl (305/256) (9258847923163/25000000000000) (1851770020679/5000000000000) (92889066520901/100000000000000) (46444535185053/50000000000000) (13716202378281/100000000000000) (13716208837943/100000000000000) (-36283797621719/50000000000000) (-36283791162057/50000000000000) (68803659251327/100000000000000) (34401839152021/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(305/256) = (305/128) by norm_num] at h12
  exact h12

theorem cs_25 : ((-28034523054581/50000000000000) ≤ Real.cos (1109/512) ∧ Real.cos (1109/512) ≤ (-14017257251421/25000000000000)) ∧ ((16560508733467/20000000000000) ≤ Real.sin (1109/512) ∧ Real.sin (1109/512) ≤ (16560512629963/20000000000000)) := by
  have h0 := trig_base (1109/2097152) (99999986017871/100000000000000) (99999986017873/100000000000000) (52881238379/100000000000000) (52881238381/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1109/2097152) (99999986017871/100000000000000) (99999986017873/100000000000000) (52881238379/100000000000000) (52881238381/100000000000000) (99999972035743/100000000000000) (24999993008937/25000000000000) (49999972035743/50000000000000) (12499993008937/12500000000000) (10576246197/10000000000000) (4230498479/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/2097152) = (1109/1048576) by norm_num] at h1
  have h2 := trig_dbl (1109/1048576) (49999972035743/50000000000000) (12499993008937/12500000000000) (10576246197/10000000000000) (4230498479/4000000000000) (99999888143003/100000000000000) (6249993008939/6250000000000) (49999888143003/50000000000000) (3124993008939/3125000000000) (211524805637/100000000000000) (13220300353/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/1048576) = (1109/524288) by norm_num] at h2
  have h3 := trig_dbl (1109/524288) (49999888143003/50000000000000) (3124993008939/3125000000000) (211524805637/100000000000000) (13220300353/6250000000000) (3124986017891/3125000000000) (99999552572597/100000000000000) (1562486017891/1562500000000) (49999552572597/50000000000000) (105762166213/25000000000000) (3384389319/800000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/524288) = (1109/262144) by norm_num] at h3
  have h4 := trig_dbl (1109/262144) (1562486017891/1562500000000) (49999552572597/50000000000000) (105762166213/25000000000000) (3384389319/800000000000) (19999642059611/20000000000000) (24999552574599/25000000000000) (9999642059611/10000000000000) (12499552574599/12500000000000) (846089758359/100000000000000) (105761219801/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/262144) = (1109/131072) by norm_num] at h4
  have h5 := trig_dbl (1109/131072) (9999642059611/10000000000000) (12499552574599/12500000000000) (846089758359/100000000000000) (105761219801/12500000000000) (99992841320341/100000000000000) (49996420660853/50000000000000) (49992841320341/50000000000000) (24996420660853/25000000000000) (846059473389/50000000000000) (1692118946889/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/131072) = (1109/65536) by norm_num] at h5
  have h6 := trig_dbl (1109/65536) (49992841320341/50000000000000) (24996420660853/25000000000000) (846059473389/50000000000000) (1692118946889/100000000000000) (99971367331231/100000000000000) (99971367336691/100000000000000) (49971367331231/50000000000000) (49971367336691/50000000000000) (422969170007/12500000000000) (3383753360371/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/65536) = (1109/32768) by norm_num] at h6
  have h7 := trig_dbl (1109/32768) (49971367331231/50000000000000) (49971367336691/50000000000000) (422969170007/12500000000000) (3383753360371/100000000000000) (3121421941191/3125000000000) (99885502139941/100000000000000) (1558921941191/1562500000000) (49885502139941/50000000000000) (1352726256909/20000000000000) (1352726257183/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/32768) = (1109/16384) by norm_num] at h7
  have h8 := trig_dbl (1109/16384) (1558921941191/1562500000000) (49885502139941/50000000000000) (1352726256909/20000000000000) (1352726257183/20000000000000) (49771266431523/50000000000000) (99542532950163/100000000000000) (24771266431523/25000000000000) (49542532950163/50000000000000) (13496285710851/100000000000000) (3374071429873/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/16384) = (1109/8192) by norm_num] at h8
  have h9 := trig_dbl (1109/8192) (24771266431523/25000000000000) (49542532950163/50000000000000) (13496285710851/100000000000000) (3374071429873/25000000000000) (98178502499439/100000000000000) (1227231285559/1250000000000) (48178502499439/50000000000000) (602231285559/625000000000) (5349121426871/20000000000000) (2674560719851/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/8192) = (1109/4096) by norm_num] at h9
  have h10 := trig_dbl (1109/4096) (48178502499439/50000000000000) (602231285559/625000000000) (5349121426871/20000000000000) (2674560719851/10000000000000) (92846724123537/100000000000000) (23211681363587/25000000000000) (42846724123537/50000000000000) (10711681363587/12500000000000) (51542532006861/100000000000000) (3221408281243/6250000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/4096) = (1109/2048) by norm_num] at h10
  have h11 := trig_dbl (1109/2048) (42846724123537/50000000000000) (10711681363587/12500000000000) (51542532006861/100000000000000) (3221408281243/6250000000000) (73433670724739/100000000000000) (73433675286411/100000000000000) (23433670724739/50000000000000) (23433675286411/50000000000000) (88337145981061/100000000000000) (88337149569781/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/2048) = (1109/1024) by norm_num] at h11
  have h12 := trig_dbl (1109/1024) (23433670724739/50000000000000) (23433675286411/50000000000000) (88337145981061/100000000000000) (88337149569781/100000000000000) (21965476945419/100000000000000) (10982742748579/50000000000000) (-28034523054581/50000000000000) (-14017257251421/25000000000000) (16560508733467/20000000000000) (16560512629963/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1109/1024) = (1109/512) by norm_num] at h12
  exact h12

theorem cs_26 : ((-6951001907337/10000000000000) ≤ Real.cos (4791/2048) ∧ Real.cos (4791/2048) ≤ (-108609383319/156250000000)) ∧ ((7189128421381/10000000000000) ≤ Real.sin (4791/2048) ∧ Real.sin (4791/2048) ≤ (71891303388707/100000000000000)) := by
  have h0 := trig_base (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (49999983690429/50000000000000) (99999967380863/100000000000000) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8388608) = (4791/4194304) by norm_num] at h1
  have h2 := trig_dbl (4791/4194304) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) (49999934761737/50000000000000) (19999973904699/20000000000000) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/4194304) = (4791/2097152) by norm_num] at h2
  have h3 := trig_dbl (4791/2097152) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) (6249967380911/6250000000000) (99999478094661/100000000000000) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/2097152) = (4791/1048576) by norm_num] at h3
  have h4 := trig_dbl (4791/1048576) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) (99997912389199/100000000000000) (4999895619477/5000000000000) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/1048576) = (4791/524288) by norm_num] at h4
  have h5 := trig_dbl (4791/524288) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) (1249895621639/1250000000000) (19998329946497/20000000000000) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/524288) = (4791/262144) by norm_num] at h5
  have h6 := trig_dbl (4791/262144) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) (99966601713559/100000000000000) (99966601719019/100000000000000) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/262144) = (4791/131072) by norm_num] at h6
  have h7 := trig_dbl (4791/131072) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) (99866451472057/100000000000000) (99866451493883/100000000000000) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/131072) = (4791/65536) by norm_num] at h7
  have h8 := trig_dbl (4791/65536) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) (497332596483/500000000000) (12433314922959/12500000000000) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/65536) = (4791/32768) by norm_num] at h8
  have h9 := trig_dbl (4791/32768) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) (24469365313209/25000000000000) (3058670674919/3125000000000) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/32768) = (4791/16384) by norm_num] at h9
  have h10 := trig_dbl (4791/16384) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) (2865314120021/3125000000000) (22922513290113/25000000000000) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/16384) = (4791/8192) by norm_num] at h10
  have h11 := trig_dbl (4791/8192) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) (17380604224779/25000000000000) (69522421300853/100000000000000) (4880604224779/12500000000000) (19522421300853/50000000000000) (11507809936091/12500000000000) (5753905205393/6250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8192) = (4791/4096) by norm_num] at h11
  have h12 := trig_dbl (4791/4096) (4880604224779/12500000000000) (19522421300853/50000000000000) (11507809936091/12500000000000) (5753905205393/6250000000000) (3048998092663/20000000000000) (47640616681/312500000000) (-6951001907337/10000000000000) (-108609383319/156250000000) (7189128421381/10000000000000) (71891303388707/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/4096) = (4791/2048) by norm_num] at h12
  exact h12

theorem cs_27 : ((-38439845177263/50000000000000) ≤ Real.cos (5013/2048) ∧ Real.cos (5013/2048) ≤ (-1921991966633/2500000000000)) ∧ ((12789859799817/20000000000000) ≤ Real.sin (5013/2048) ∧ Real.sin (5013/2048) ≤ (15987329457619/25000000000000)) := by
  have h0 := trig_base (5013/8388608) (4999999107197/5000000000000) (49999991071971/50000000000000) (29879806647/50000000000000) (3734975831/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5013/8388608) (4999999107197/5000000000000) (49999991071971/50000000000000) (29879806647/50000000000000) (3734975831/6250000000000) (99999964287883/100000000000000) (6249997767993/6250000000000) (49999964287883/50000000000000) (3124997767993/3125000000000) (59759602623/50000000000000) (119519205251/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/8388608) = (5013/4194304) by norm_num] at h1
  have h2 := trig_dbl (5013/4194304) (49999964287883/50000000000000) (3124997767993/3125000000000) (59759602623/50000000000000) (119519205251/100000000000000) (99999857151583/100000000000000) (24999964287901/25000000000000) (49999857151583/50000000000000) (12499964287901/12500000000000) (2987977997/1250000000000) (239038239771/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/4194304) = (5013/2097152) by norm_num] at h2
  have h3 := trig_dbl (5013/2097152) (49999857151583/50000000000000) (12499964287901/12500000000000) (2987977997/1250000000000) (239038239771/100000000000000) (24999857151787/25000000000000) (99999428607233/100000000000000) (12499857151787/12500000000000) (49999428607233/50000000000000) (47807511367/10000000000000) (478075113693/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/2097152) = (5013/1048576) by norm_num] at h3
  have h4 := trig_dbl (5013/1048576) (12499857151787/12500000000000) (49999428607233/50000000000000) (47807511367/10000000000000) (478075113693/100000000000000) (99997714441651/100000000000000) (12499714305249/12500000000000) (49997714441651/50000000000000) (6249714305249/6250000000000) (956139300591/100000000000000) (5975870629/625000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/1048576) = (5013/524288) by norm_num] at h4
  have h5 := trig_dbl (5013/524288) (49997714441651/50000000000000) (6249714305249/6250000000000) (956139300591/100000000000000) (5975870629/625000000000) (19998171595111/20000000000000) (2499771449423/2500000000000) (9998171595111/10000000000000) (1249771449423/1250000000000) (382438237739/20000000000000) (1912191188807/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/524288) = (5013/262144) by norm_num] at h5
  have h6 := trig_dbl (5013/262144) (9998171595111/10000000000000) (1249771449423/1250000000000) (382438237739/20000000000000) (1912191188807/100000000000000) (24990858811321/25000000000000) (12495429406343/12500000000000) (12490858811321/12500000000000) (6245429406343/6250000000000) (1911841562723/50000000000000) (152947325031/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/262144) = (5013/131072) by norm_num] at h6
  have h7 := trig_dbl (5013/131072) (12490858811321/12500000000000) (6245429406343/6250000000000) (1911841562723/50000000000000) (152947325031/4000000000000) (99853794460387/100000000000000) (24963448620553/25000000000000) (49853794460387/50000000000000) (12463448620553/12500000000000) (1910443442367/25000000000000) (7641773770961/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/131072) = (5013/65536) by norm_num] at h7
  have h8 := trig_dbl (5013/65536) (49853794460387/50000000000000) (12463448620553/12500000000000) (1910443442367/25000000000000) (7641773770961/100000000000000) (4970801644197/5000000000000) (49708016485493/50000000000000) (2470801644197/2500000000000) (24708016485493/25000000000000) (15238856752633/100000000000000) (7619428381141/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/65536) = (5013/32768) by norm_num] at h8
  have h9 := trig_dbl (5013/32768) (2470801644197/2500000000000) (24708016485493/25000000000000) (15238856752633/100000000000000) (7619428381141/50000000000000) (19535554447893/20000000000000) (3052430393237/3125000000000) (9535554447893/10000000000000) (1489930393237/1562500000000) (3012175385607/10000000000000) (30121753928203/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/32768) = (5013/16384) by norm_num] at h9
  have h10 := trig_dbl (5013/16384) (9535554447893/10000000000000) (1489930393237/1562500000000) (3012175385607/10000000000000) (30121753928203/100000000000000) (90926798628731/100000000000000) (90926799941279/100000000000000) (40926798628731/50000000000000) (40926799941279/50000000000000) (57445524792117/100000000000000) (28722762672151/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/16384) = (5013/8192) by norm_num] at h10
  have h11 := trig_dbl (5013/8192) (40926798628731/50000000000000) (40926799941279/50000000000000) (57445524792117/100000000000000) (28722762672151/50000000000000) (67000113839867/100000000000000) (67000118137339/100000000000000) (17000113839867/50000000000000) (17000118137339/50000000000000) (94042457011549/100000000000000) (94042460931517/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/8192) = (5013/4096) by norm_num] at h11
  have h12 := trig_dbl (5013/4096) (17000113839867/50000000000000) (17000118137339/50000000000000) (94042457011549/100000000000000) (94042460931517/100000000000000) (11560154822737/100000000000000) (578008033367/5000000000000) (-38439845177263/50000000000000) (-1921991966633/2500000000000) (12789859799817/20000000000000) (15987329457619/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5013/4096) = (5013/2048) by norm_num] at h12
  exact h12

theorem cs_28 : ((-39785249086403/50000000000000) ≤ Real.cos (10203/4096) ∧ Real.cos (10203/4096) ≤ (-39785241606417/50000000000000)) ∧ ((60568435167427/100000000000000) ≤ Real.sin (10203/4096) ∧ Real.sin (10203/4096) ≤ (60568460830393/100000000000000)) := by
  have h0 := trig_base (10203/16777216) (99999981507909/100000000000000) (12499997688489/12500000000000) (30407307657/50000000000000) (60814615317/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10203/16777216) (99999981507909/100000000000000) (12499997688489/12500000000000) (30407307657/50000000000000) (60814615317/100000000000000) (99999963015821/100000000000000) (24999990753957/25000000000000) (49999963015821/50000000000000) (12499990753957/12500000000000) (15203651017/12500000000000) (121629208143/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/16777216) = (10203/8388608) by norm_num] at h1
  have h2 := trig_dbl (10203/8388608) (49999963015821/50000000000000) (12499990753957/12500000000000) (15203651017/12500000000000) (121629208143/100000000000000) (49999926031669/50000000000000) (99999852063367/100000000000000) (24999926031669/25000000000000) (49999852063367/50000000000000) (243258236337/100000000000000) (3800909943/1562500000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/8388608) = (10203/4194304) by norm_num] at h2
  have h3 := trig_dbl (10203/4194304) (24999926031669/25000000000000) (49999852063367/50000000000000) (243258236337/100000000000000) (3800909943/1562500000000) (99999408254227/100000000000000) (12499926031793/12500000000000) (49999408254227/50000000000000) (6249926031793/6250000000000) (486515033201/100000000000000) (30407189577/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/4194304) = (10203/2097152) by norm_num] at h3
  have h4 := trig_dbl (10203/2097152) (49999408254227/50000000000000) (6249926031793/6250000000000) (486515033201/100000000000000) (30407189577/6250000000000) (49998816515457/50000000000000) (99997633031383/100000000000000) (24998816515457/25000000000000) (49997633031383/50000000000000) (973018550673/100000000000000) (486509275369/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/2097152) = (10203/1048576) by norm_num] at h4
  have h5 := trig_dbl (10203/1048576) (24998816515457/25000000000000) (49997633031383/50000000000000) (973018550673/100000000000000) (486509275369/50000000000000) (99990532347757/100000000000000) (49995266174817/50000000000000) (49990532347757/50000000000000) (24995266174817/25000000000000) (7601347567/390625000000) (972972488651/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/1048576) = (10203/524288) by norm_num] at h5
  have h6 := trig_dbl (10203/524288) (49990532347757/50000000000000) (24995266174817/25000000000000) (7601347567/390625000000) (972972488651/50000000000000) (19992426595297/20000000000000) (99962132983993/100000000000000) (9992426595297/10000000000000) (49962132983993/50000000000000) (389115301309/10000000000000) (3891153013537/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/524288) = (10203/262144) by norm_num] at h6
  have h7 := trig_dbl (10203/262144) (9992426595297/10000000000000) (49962132983993/50000000000000) (389115301309/10000000000000) (3891153013537/100000000000000) (49924294631199/50000000000000) (99848589292409/100000000000000) (24924294631199/25000000000000) (49848589292409/50000000000000) (3888206085437/50000000000000) (7776412172937/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/262144) = (10203/131072) by norm_num] at h7
  have h8 := trig_dbl (10203/131072) (24924294631199/25000000000000) (49848589292409/50000000000000) (3888206085437/50000000000000) (7776412172937/100000000000000) (1987905481161/2000000000000) (99395274177731/100000000000000) (987905481161/1000000000000) (49395274177731/50000000000000) (387643176241/2500000000000) (1550572706309/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/131072) = (10203/65536) by norm_num] at h8
  have h9 := trig_dbl (10203/65536) (987905481161/1000000000000) (49395274177731/50000000000000) (387643176241/2500000000000) (1550572706309/10000000000000) (48797861985397/50000000000000) (97595724443729/100000000000000) (23797861985397/25000000000000) (47595724443729/50000000000000) (30636385483451/100000000000000) (239346762377/781250000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/65536) = (10203/32768) by norm_num] at h9
  have h10 := trig_dbl (10203/32768) (23797861985397/25000000000000) (47595724443729/50000000000000) (30636385483451/100000000000000) (239346762377/781250000000) (141584558769/156250000000) (11326764926617/12500000000000) (63459558769/78125000000) (5076764926617/6250000000000) (29163218938663/50000000000000) (14581609662201/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/32768) = (10203/16384) by norm_num] at h10
  have h11 := trig_dbl (10203/16384) (63459558769/78125000000) (5076764926617/6250000000000) (29163218938663/50000000000000) (14581609662201/25000000000000) (32990130988287/50000000000000) (65980267827529/100000000000000) (7990130988287/25000000000000) (15980267827529/50000000000000) (47377536156961/50000000000000) (94755077768553/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/16384) = (10203/8192) by norm_num] at h11
  have h12 := trig_dbl (10203/8192) (7990130988287/25000000000000) (15980267827529/50000000000000) (47377536156961/50000000000000) (94755077768553/100000000000000) (10214750913597/100000000000000) (10214758393583/100000000000000) (-39785249086403/50000000000000) (-39785241606417/50000000000000) (60568435167427/100000000000000) (60568460830393/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10203/8192) = (10203/4096) by norm_num] at h12
  exact h12

theorem cs_29 : ((-41063334613007/50000000000000) ≤ Real.cos (10381/4096) ∧ Real.cos (10381/4096) ≤ (-20531664788401/25000000000000)) ∧ ((57054446535881/100000000000000) ≤ Real.sin (10381/4096) ∧ Real.sin (10381/4096) ≤ (1782952031611/3125000000000)) := by
  have h0 := trig_base (10381/16777216) (99999980857061/100000000000000) (99999980857063/100000000000000) (966805903/1562500000000) (30937788897/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10381/16777216) (99999980857061/100000000000000) (99999980857063/100000000000000) (966805903/1562500000000) (30937788897/50000000000000) (799999693713/800000000000) (9999996171413/10000000000000) (399999693713/400000000000) (4999996171413/5000000000000) (61875565947/50000000000000) (123751131899/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/16777216) = (10381/8388608) by norm_num] at h1
  have h2 := trig_dbl (10381/8388608) (399999693713/400000000000) (4999996171413/5000000000000) (61875565947/50000000000000) (123751131899/100000000000000) (49999923428279/50000000000000) (99999846856579/100000000000000) (24999923428279/25000000000000) (49999846856579/50000000000000) (247502074271/100000000000000) (123751037141/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/8388608) = (10381/4194304) by norm_num] at h2
  have h3 := trig_dbl (10381/4194304) (24999923428279/25000000000000) (49999846856579/50000000000000) (247502074271/100000000000000) (123751037141/50000000000000) (9999938742717/10000000000000) (19999877485451/20000000000000) (4999938742717/5000000000000) (9999877485451/10000000000000) (495002632409/100000000000000) (30937664527/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/4194304) = (10381/2097152) by norm_num] at h3
  have h4 := trig_dbl (10381/2097152) (4999938742717/5000000000000) (9999877485451/10000000000000) (495002632409/100000000000000) (30937664527/6250000000000) (99997549723689/100000000000000) (9999754972403/10000000000000) (49997549723689/50000000000000) (4999754972403/5000000000000) (989993135811/100000000000000) (49499656793/5000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/2097152) = (10381/1048576) by norm_num] at h4
  have h5 := trig_dbl (10381/1048576) (49997549723689/50000000000000) (4999754972403/5000000000000) (989993135811/100000000000000) (49499656793/5000000000000) (9999019913491/10000000000000) (3999607965451/4000000000000) (4999019913491/5000000000000) (1999607965451/2000000000000) (247486155169/12500000000000) (395977848293/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/1048576) = (10381/524288) by norm_num] at h5
  have h6 := trig_dbl (10381/524288) (4999019913491/5000000000000) (1999607965451/2000000000000) (247486155169/12500000000000) (395977848293/20000000000000) (49980400190959/50000000000000) (49980400193689/50000000000000) (24980400190959/25000000000000) (24980400193689/25000000000000) (395900229761/10000000000000) (791800459589/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/524288) = (10381/262144) by norm_num] at h6
  have h7 := trig_dbl (10381/262144) (24980400190959/25000000000000) (24980400193689/25000000000000) (395900229761/10000000000000) (791800459589/20000000000000) (49921631496037/50000000000000) (49921631506949/50000000000000) (24921631496037/25000000000000) (24921631506949/25000000000000) (7911796940097/100000000000000) (7911796941633/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/262144) = (10381/131072) by norm_num] at h7
  have h8 := trig_dbl (10381/131072) (24921631496037/25000000000000) (24921631506949/25000000000000) (7911796940097/100000000000000) (7911796941633/100000000000000) (49687017313941/50000000000000) (19874806942981/20000000000000) (24687017313941/25000000000000) (9874806942981/10000000000000) (3154798205001/20000000000000) (630959641399/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/131072) = (10381/65536) by norm_num] at h8
  have h9 := trig_dbl (10381/65536) (24687017313941/25000000000000) (9874806942981/10000000000000) (3154798205001/20000000000000) (630959641399/4000000000000) (97511811817411/100000000000000) (48755906080573/50000000000000) (47511811817411/50000000000000) (23755906080573/25000000000000) (31153023163539/100000000000000) (31153023238139/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/65536) = (10381/32768) by norm_num] at h9
  have h10 := trig_dbl (10381/32768) (47511811817411/50000000000000) (23755906080573/25000000000000) (31153023163539/100000000000000) (31153023238139/100000000000000) (90294890486923/100000000000000) (90294891793441/100000000000000) (40294890486923/50000000000000) (40294891793441/50000000000000) (2960273148179/5000000000000) (14801365883423/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/32768) = (10381/16384) by norm_num] at h10
  have h11 := trig_dbl (10381/16384) (40294890486923/50000000000000) (40294891793441/50000000000000) (2960273148179/5000000000000) (14801365883423/25000000000000) (16236781993531/25000000000000) (12989426437161/20000000000000) (3736781993531/12500000000000) (2989426437161/10000000000000) (95427105853801/100000000000000) (47713554933413/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/16384) = (10381/8192) by norm_num] at h11
  have h12 := trig_dbl (10381/8192) (3736781993531/12500000000000) (2989426437161/10000000000000) (95427105853801/100000000000000) (47713554933413/50000000000000) (8936665386993/100000000000000) (4468335211599/50000000000000) (-41063334613007/50000000000000) (-20531664788401/25000000000000) (57054446535881/100000000000000) (1782952031611/3125000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10381/8192) = (10381/4096) by norm_num] at h12
  exact h12

theorem cs_30 : ((-42257361371863/50000000000000) ≤ Real.cos (5279/2048) ∧ Real.cos (5279/2048) ≤ (-42257356732653/50000000000000)) ∧ ((26726678216809/50000000000000) ≤ Real.sin (5279/2048) ∧ Real.sin (5279/2048) ≤ (53453374705699/100000000000000)) := by
  have h0 := trig_base (5279/8388608) (99999980198707/100000000000000) (99999980198709/100000000000000) (62930579799/100000000000000) (62930579801/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5279/8388608) (99999980198707/100000000000000) (99999980198709/100000000000000) (62930579799/100000000000000) (62930579801/100000000000000) (99999960397417/100000000000000) (49999980198711/50000000000000) (49999960397417/50000000000000) (24999980198711/25000000000000) (5034445387/4000000000000) (3146528367/2500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/8388608) = (5279/4194304) by norm_num] at h1
  have h2 := trig_dbl (5279/4194304) (49999960397417/50000000000000) (24999980198711/25000000000000) (5034445387/4000000000000) (3146528367/2500000000000) (9999984158973/10000000000000) (99999841589751/100000000000000) (4999984158973/5000000000000) (49999841589751/50000000000000) (62930517493/25000000000000) (251722069983/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/4194304) = (5279/2097152) by norm_num] at h2
  have h3 := trig_dbl (5279/2097152) (4999984158973/5000000000000) (49999841589751/50000000000000) (62930517493/25000000000000) (251722069983/100000000000000) (99999366359923/100000000000000) (12499920795001/12500000000000) (49999366359923/50000000000000) (6249920795001/6250000000000) (503442544929/100000000000000) (62930318119/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/2097152) = (5279/1048576) by norm_num] at h3
  have h4 := trig_dbl (5279/1048576) (49999366359923/50000000000000) (6249920795001/6250000000000) (503442544929/100000000000000) (62930318119/12500000000000) (99997465455751/100000000000000) (24999366364023/25000000000000) (49997465455751/50000000000000) (12499366364023/12500000000000) (1006872329803/100000000000000) (1006872329851/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/1048576) = (5279/524288) by norm_num] at h4
  have h5 := trig_dbl (5279/524288) (49997465455751/50000000000000) (12499366364023/12500000000000) (1006872329803/100000000000000) (1006872329851/100000000000000) (2499746551999/2500000000000) (3999594483253/4000000000000) (1249746551999/1250000000000) (1999594483253/2000000000000) (2013642581107/100000000000000) (2013642581217/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/524288) = (5279/262144) by norm_num] at h5
  have h6 := trig_dbl (5279/262144) (1249746551999/1250000000000) (1999594483253/2000000000000) (2013642581107/100000000000000) (2013642581217/100000000000000) (12494931553867/12500000000000) (24989863109099/25000000000000) (6244931553867/6250000000000) (12489863109099/12500000000000) (2013234298157/50000000000000) (805293719329/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/262144) = (5279/131072) by norm_num] at h6
  have h7 := trig_dbl (5279/131072) (6244931553867/6250000000000) (12489863109099/12500000000000) (2013234298157/50000000000000) (805293719329/20000000000000) (49918937743979/50000000000000) (99837875509781/100000000000000) (24918937743979/25000000000000) (49837875509781/50000000000000) (1005800831511/12500000000000) (804640665363/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/131072) = (5279/65536) by norm_num] at h7
  have h8 := trig_dbl (5279/65536) (24918937743979/25000000000000) (49837875509781/50000000000000) (1005800831511/12500000000000) (804640665363/10000000000000) (6209534582883/6250000000000) (49676276706569/50000000000000) (3084534582883/3125000000000) (24676276706569/25000000000000) (16040632514089/100000000000000) (4010158131047/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/65536) = (5279/32768) by norm_num] at h8
  have h9 := trig_dbl (5279/32768) (3084534582883/3125000000000) (24676276706569/25000000000000) (16040632514089/100000000000000) (4010158131047/25000000000000) (24356745198083/25000000000000) (48713490567933/50000000000000) (11856745198083/12500000000000) (23713490567933/25000000000000) (1979115428841/6250000000000) (31665846937221/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/32768) = (5279/16384) by norm_num] at h9
  have h10 := trig_dbl (5279/16384) (11856745198083/12500000000000) (23713490567933/25000000000000) (1979115428841/6250000000000) (31665846937221/100000000000000) (89972740283049/100000000000000) (11246592698309/12500000000000) (39972740283049/50000000000000) (4996592698309/6250000000000) (1877269388589/3125000000000) (60072621013713/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/16384) = (5279/8192) by norm_num] at h10
  have h11 := trig_dbl (5279/8192) (39972740283049/50000000000000) (4996592698309/6250000000000) (1877269388589/3125000000000) (60072621013713/100000000000000) (63912798629443/100000000000000) (12782560559511/20000000000000) (13912798629443/50000000000000) (2782560559511/10000000000000) (48025345095287/50000000000000) (96050694248129/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/8192) = (5279/4096) by norm_num] at h11
  have h12 := trig_dbl (5279/4096) (13912798629443/50000000000000) (2782560559511/10000000000000) (48025345095287/50000000000000) (96050694248129/100000000000000) (7742638628137/100000000000000) (7742643267347/100000000000000) (-42257361371863/50000000000000) (-42257356732653/50000000000000) (26726678216809/50000000000000) (53453374705699/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5279/4096) = (5279/2048) by norm_num] at h12
  exact h12

theorem cs_31 : ((-39117876322229/50000000000000) ≤ Real.cos (5057/2048) ∧ Real.cos (5057/2048) ≤ (-19558935339699/25000000000000)) ∧ ((15570739156121/25000000000000) ≤ Real.sin (5057/2048) ∧ Real.sin (5057/2048) ≤ (15570743843837/25000000000000)) := by
  have h0 := trig_base (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5057/8388608) (99999981829113/100000000000000) (19999996365823/20000000000000) (60284134073/100000000000000) (15071033519/25000000000000) (99999963658229/100000000000000) (49999981829117/50000000000000) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8388608) = (5057/4194304) by norm_num] at h1
  have h2 := trig_dbl (5057/4194304) (49999963658229/50000000000000) (24999981829117/25000000000000) (120568246237/100000000000000) (30142061561/25000000000000) (12499981829121/12500000000000) (99999854632989/100000000000000) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/4194304) = (5057/2097152) by norm_num] at h2
  have h3 := trig_dbl (5057/2097152) (6249981829121/6250000000000) (49999854632989/50000000000000) (241136317207/100000000000000) (120568158611/50000000000000) (99999418532717/100000000000000) (49999709266401/50000000000000) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/2097152) = (5057/1048576) by norm_num] at h3
  have h4 := trig_dbl (5057/1048576) (49999418532717/50000000000000) (24999709266401/25000000000000) (482271232283/100000000000000) (241135616157/50000000000000) (12499709268049/12500000000000) (99997674144733/100000000000000) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/1048576) = (5057/524288) by norm_num] at h4
  have h5 := trig_dbl (5057/524288) (6249709268049/6250000000000) (49997674144733/50000000000000) (60283202973/6250000000000) (60283202977/6250000000000) (3124709274811/3125000000000) (99990696795317/100000000000000) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/524288) = (5057/262144) by norm_num] at h5
  have h6 := trig_dbl (5057/262144) (1562209274811/1562500000000) (49990696795317/50000000000000) (1928972760719/100000000000000) (1928972760861/100000000000000) (99962790637793/100000000000000) (99962790643253/100000000000000) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/262144) = (5057/131072) by norm_num] at h6
  have h7 := trig_dbl (5057/131072) (49962790637793/50000000000000) (49962790643253/50000000000000) (771445539239/20000000000000) (1928613848293/50000000000000) (99851217932637/100000000000000) (49925608977231/50000000000000) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/131072) = (5057/65536) by norm_num] at h7
  have h8 := trig_dbl (5057/65536) (49851217932637/50000000000000) (24925608977231/25000000000000) (7708714393091/100000000000000) (1927178598679/25000000000000) (9940575717469/10000000000000) (99405757261731/100000000000000) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/65536) = (5057/32768) by norm_num] at h8
  have h9 := trig_dbl (5057/32768) (4940575717469/5000000000000) (49405757261731/50000000000000) (15371552047617/100000000000000) (3842888014397/25000000000000) (97637153680177/100000000000000) (24409288506051/25000000000000) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/32768) = (5057/16384) by norm_num] at h9
  have h10 := trig_dbl (5057/16384) (47637153680177/50000000000000) (11909288506051/12500000000000) (15188863357253/50000000000000) (30377726787731/100000000000000) (709155753359/781250000000) (9077193774103/10000000000000) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/16384) = (5057/8192) by norm_num] at h10
  have h11 := trig_dbl (5057/8192) (318530753359/390625000000) (4077193774103/5000000000000) (57884337438133/100000000000000) (28942168997847/50000000000000) (66494032009921/100000000000000) (33247018143169/50000000000000) (16494032009921/50000000000000) (8247018143169/25000000000000) (94402261052697/100000000000000) (94402264997647/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/8192) = (5057/4096) by norm_num] at h11
  have h12 := trig_dbl (5057/4096) (16494032009921/50000000000000) (8247018143169/25000000000000) (94402261052697/100000000000000) (94402264997647/100000000000000) (10882123677771/100000000000000) (5441064660301/50000000000000) (-39117876322229/50000000000000) (-19558935339699/25000000000000) (15570739156121/25000000000000) (15570743843837/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5057/4096) = (5057/2048) by norm_num] at h12
  exact h12

theorem cs_32 : ((-41666700665571/50000000000000) ≤ Real.cos (10469/4096) ∧ Real.cos (10469/4096) ≤ (-20833347913691/25000000000000)) ∧ ((55276974361347/100000000000000) ≤ Real.sin (10469/4096) ∧ Real.sin (10469/4096) ≤ (27638496368803/50000000000000)) := by
  have h0 := trig_base (10469/16777216) (19999996106227/20000000000000) (99999980531137/100000000000000) (12480019713/20000000000000) (62400098567/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10469/16777216) (19999996106227/20000000000000) (99999980531137/100000000000000) (12480019713/20000000000000) (62400098567/100000000000000) (99999961062273/100000000000000) (49999980531139/50000000000000) (49999961062273/50000000000000) (24999980531139/25000000000000) (3900005401/3125000000000) (124800172837/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/16777216) = (10469/8388608) by norm_num] at h1
  have h2 := trig_dbl (10469/8388608) (49999961062273/50000000000000) (24999980531139/25000000000000) (3900005401/3125000000000) (124800172837/100000000000000) (1562497566393/1562500000000) (99999844249173/100000000000000) (781247566393/781250000000) (49999844249173/50000000000000) (124800075643/50000000000000) (249600151297/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/8388608) = (10469/4194304) by norm_num] at h2
  have h3 := trig_dbl (10469/4194304) (781247566393/781250000000) (49999844249173/50000000000000) (124800075643/50000000000000) (249600151297/100000000000000) (49999688498789/50000000000000) (99999376997663/100000000000000) (24999688498789/25000000000000) (49999376997663/50000000000000) (249599373777/50000000000000) (499198747577/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/4194304) = (10469/2097152) by norm_num] at h3
  have h4 := trig_dbl (10469/2097152) (24999688498789/25000000000000) (49999376997663/50000000000000) (249599373777/50000000000000) (499198747577/100000000000000) (99997508005837/100000000000000) (49998754003089/50000000000000) (49997508005837/50000000000000) (24998754003089/25000000000000) (499192527513/50000000000000) (39935402203/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/2097152) = (10469/1048576) by norm_num] at h4
  have h5 := trig_dbl (10469/1048576) (49997508005837/50000000000000) (24998754003089/25000000000000) (499192527513/50000000000000) (39935402203/4000000000000) (99990032271749/100000000000000) (49995016136557/50000000000000) (49990032271749/50000000000000) (24995016136557/25000000000000) (998335295631/50000000000000) (15973364731/800000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/1048576) = (10469/524288) by norm_num] at h5
  have h6 := trig_dbl (10469/524288) (49990032271749/50000000000000) (24995016136557/25000000000000) (998335295631/50000000000000) (15973364731/800000000000) (4998006653061/5000000000000) (2499003326667/2500000000000) (2498006653061/2500000000000) (1249003326667/1250000000000) (3992545091729/100000000000000) (798509018413/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/524288) = (10469/262144) by norm_num] at h6
  have h7 := trig_dbl (10469/262144) (2498006653061/2500000000000) (1249003326667/1250000000000) (3992545091729/100000000000000) (798509018413/20000000000000) (6240037238737/6250000000000) (19968119168323/20000000000000) (3115037238737/3125000000000) (9968119168323/10000000000000) (1994680840357/25000000000000) (1994680840743/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/262144) = (10469/131072) by norm_num] at h7
  have h8 := trig_dbl (10469/131072) (3115037238737/3125000000000) (9968119168323/10000000000000) (1994680840357/25000000000000) (1994680840743/25000000000000) (49681699833437/50000000000000) (99363399753889/100000000000000) (24681699833437/25000000000000) (49363399753889/50000000000000) (7953286524297/50000000000000) (7953286529319/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/131072) = (10469/65536) by norm_num] at h8
  have h9 := trig_dbl (10469/65536) (24681699833437/25000000000000) (49363399753889/50000000000000) (7953286524297/50000000000000) (7953286529319/50000000000000) (97469809066861/100000000000000) (9746980941049/10000000000000) (47469809066861/50000000000000) (4746980941049/5000000000000) (15704050454561/50000000000000) (12268789447/39062500000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/65536) = (10469/32768) by norm_num] at h9
  have h10 := trig_dbl (10469/32768) (47469809066861/50000000000000) (4746980941049/5000000000000) (15704050454561/50000000000000) (12268789447/39062500000) (90135310913769/100000000000000) (9013531221873/10000000000000) (40135310913769/50000000000000) (4013531221873/5000000000000) (14909365533087/25000000000000) (14909365676711/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/32768) = (10469/16384) by norm_num] at h10
  have h11 := trig_dbl (10469/16384) (40135310913769/50000000000000) (4013531221873/5000000000000) (14909365533087/25000000000000) (14909365676711/25000000000000) (16108431821449/25000000000000) (32216865737899/50000000000000) (3608431821449/12500000000000) (7216865737899/25000000000000) (23935680847899/25000000000000) (95742727426883/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/16384) = (10469/8192) by norm_num] at h11
  have h12 := trig_dbl (10469/8192) (3608431821449/12500000000000) (7216865737899/25000000000000) (23935680847899/25000000000000) (95742727426883/100000000000000) (8333299334429/100000000000000) (4166652086309/50000000000000) (-41666700665571/50000000000000) (-20833347913691/25000000000000) (55276974361347/100000000000000) (27638496368803/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10469/8192) = (10469/4096) by norm_num] at h12
  exact h12

theorem cs_33 : ((-43372491020379/50000000000000) ≤ Real.cos (10735/4096) ∧ Real.cos (10735/4096) ≤ (-43372485180539/50000000000000)) ∧ ((6219058121807/12500000000000) ≤ Real.sin (10735/4096) ∧ Real.sin (10735/4096) ≤ (24876244898939/50000000000000)) := by
  have h0 := trig_base (10735/16777216) (49999989764611/50000000000000) (3999999181169/4000000000000) (63985581799/100000000000000) (31992790901/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10735/16777216) (49999989764611/50000000000000) (3999999181169/4000000000000) (63985581799/100000000000000) (31992790901/50000000000000) (6249997441153/6250000000000) (19999991811691/20000000000000) (3124997441153/3125000000000) (9999991811691/10000000000000) (127971137401/100000000000000) (999774511/781250000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/16777216) = (10735/8388608) by norm_num] at h1
  have h2 := trig_dbl (10735/8388608) (3124997441153/3125000000000) (9999991811691/10000000000000) (127971137401/100000000000000) (999774511/781250000000) (99999836233859/100000000000000) (3124994882309/3125000000000) (49999836233859/50000000000000) (1562494882309/1562500000000) (63985516307/25000000000000) (255942065243/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/8388608) = (10735/4194304) by norm_num] at h2
  have h3 := trig_dbl (10735/4194304) (49999836233859/50000000000000) (1562494882309/1562500000000) (63985516307/25000000000000) (255942065243/100000000000000) (24999836234127/25000000000000) (799994759493/800000000000) (12499836234127/12500000000000) (399994759493/400000000000) (51188245387/10000000000000) (511882453901/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/4194304) = (10735/2097152) by norm_num] at h3
  have h4 := trig_dbl (10735/2097152) (12499836234127/12500000000000) (399994759493/400000000000) (51188245387/10000000000000) (511882453901/100000000000000) (24999344940799/25000000000000) (19999475952733/20000000000000) (12499344940799/12500000000000) (9999475952733/10000000000000) (1023751495119/100000000000000) (204750299037/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/2097152) = (10735/1048576) by norm_num] at h4
  have h5 := trig_dbl (10735/1048576) (12499344940799/12500000000000) (9999475952733/10000000000000) (1023751495119/100000000000000) (204750299037/20000000000000) (99989519327409/100000000000000) (49994759664643/50000000000000) (49989519327409/50000000000000) (24994759664643/25000000000000) (255924461423/12500000000000) (127962230721/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/1048576) = (10735/524288) by norm_num] at h5
  have h6 := trig_dbl (10735/524288) (49989519327409/50000000000000) (24994759664643/25000000000000) (255924461423/12500000000000) (127962230721/6250000000000) (19991616340683/20000000000000) (99958081710923/100000000000000) (9991616340683/10000000000000) (49958081710923/50000000000000) (4093933059411/100000000000000) (409393305987/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/524288) = (10735/262144) by norm_num] at h6
  have h7 := trig_dbl (10735/262144) (9991616340683/10000000000000) (49958081710923/50000000000000) (4093933059411/100000000000000) (409393305987/10000000000000) (99832397099403/100000000000000) (99832397129411/100000000000000) (49832397099403/50000000000000) (49832397129411/50000000000000) (4090500845407/50000000000000) (4090500846481/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/262144) = (10735/131072) by norm_num] at h7
  have h8 := trig_dbl (10735/131072) (49832397099403/50000000000000) (49832397129411/50000000000000) (4090500845407/50000000000000) (4090500846481/50000000000000) (99330712026903/100000000000000) (49665356073267/50000000000000) (49330712026903/50000000000000) (24665356073267/25000000000000) (16307156997101/100000000000000) (16307157011203/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/131072) = (10735/65536) by norm_num] at h8
  have h9 := trig_dbl (10735/65536) (49330712026903/50000000000000) (24665356073267/25000000000000) (16307156997101/100000000000000) (16307157011203/100000000000000) (97340765963249/100000000000000) (12167595804421/12500000000000) (47340765963249/50000000000000) (5917595804421/6250000000000) (32177746632059/100000000000000) (25138864639/78125000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/65536) = (10735/32768) by norm_num] at h9
  have h10 := trig_dbl (10735/32768) (47340765963249/50000000000000) (5917595804421/6250000000000) (32177746632059/100000000000000) (25138864639/78125000000) (22411481219871/25000000000000) (89645926667523/100000000000000) (9911481219871/12500000000000) (39645926667523/50000000000000) (60932766901321/100000000000000) (15233191927363/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/32768) = (10735/16384) by norm_num] at h10
  have h11 := trig_dbl (10735/16384) (9911481219871/12500000000000) (39645926667523/50000000000000) (60932766901321/100000000000000) (15233191927363/25000000000000) (62871974381987/100000000000000) (12574396010613/20000000000000) (12871974381987/50000000000000) (2574396010613/10000000000000) (19325887194151/20000000000000) (48314720805163/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/16384) = (10735/8192) by norm_num] at h11
  have h12 := trig_dbl (10735/8192) (12871974381987/50000000000000) (2574396010613/10000000000000) (19325887194151/20000000000000) (48314720805163/50000000000000) (6627508979621/100000000000000) (6627514819461/100000000000000) (-43372491020379/50000000000000) (-43372485180539/50000000000000) (6219058121807/12500000000000) (24876244898939/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10735/8192) = (10735/4096) by norm_num] at h12
  exact h12

theorem cs_34 : ((-4416296041411/5000000000000) ≤ Real.cos (10869/4096) ∧ Real.cos (10869/4096) ≤ (-44162954978351/50000000000000)) ∧ ((46888499732353/100000000000000) ≤ Real.sin (10869/4096) ∧ Real.sin (10869/4096) ≤ (23444262155657/50000000000000)) := by
  have h0 := trig_base (10869/16777216) (49999989507489/50000000000000) (99999979014981/100000000000000) (64784283873/100000000000000) (16196070969/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10869/16777216) (49999989507489/50000000000000) (99999979014981/100000000000000) (64784283873/100000000000000) (16196070969/25000000000000) (2499998950749/2500000000000) (99999958029967/100000000000000) (1249998950749/1250000000000) (49999958029967/50000000000000) (32392135139/25000000000000) (129568540563/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/16777216) = (10869/8388608) by norm_num] at h1
  have h2 := trig_dbl (10869/8388608) (1249998950749/1250000000000) (49999958029967/50000000000000) (32392135139/25000000000000) (129568540563/100000000000000) (9999983211991/10000000000000) (99999832119939/100000000000000) (4999983211991/5000000000000) (49999832119939/50000000000000) (32392107949/12500000000000) (259136863607/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/8388608) = (10869/4194304) by norm_num] at h2
  have h3 := trig_dbl (10869/4194304) (4999983211991/5000000000000) (49999832119939/50000000000000) (32392107949/12500000000000) (259136863607/100000000000000) (99999328480767/100000000000000) (24999832120221/25000000000000) (49999328480767/50000000000000) (12499832120221/12500000000000) (518271987027/100000000000000) (259135993529/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/4194304) = (10869/2097152) by norm_num] at h3
  have h4 := trig_dbl (10869/2097152) (49999328480767/50000000000000) (12499832120221/12500000000000) (518271987027/100000000000000) (259135993529/50000000000000) (19999462788221/20000000000000) (49998656970787/50000000000000) (9999462788221/10000000000000) (24998656970787/25000000000000) (1036530052869/100000000000000) (207306010587/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/2097152) = (10869/1048576) by norm_num] at h4
  have h5 := trig_dbl (10869/1048576) (9999462788221/10000000000000) (24998656970787/25000000000000) (1036530052869/100000000000000) (207306010587/20000000000000) (12498657006627/12500000000000) (99989256054893/100000000000000) (6248657006627/6250000000000) (49989256054893/50000000000000) (2072948738507/100000000000000) (2072948738659/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/1048576) = (10869/524288) by norm_num] at h5
  have h6 := trig_dbl (10869/524288) (6248657006627/6250000000000) (49989256054893/50000000000000) (2072948738507/100000000000000) (2072948738659/100000000000000) (99957028829359/100000000000000) (99957028836867/100000000000000) (49957028829359/50000000000000) (49957028836867/50000000000000) (51812582637/1250000000000) (207250330571/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/524288) = (10869/262144) by norm_num] at h6
  have h7 := trig_dbl (10869/262144) (49957028829359/50000000000000) (49957028836867/50000000000000) (51812582637/1250000000000) (207250330571/5000000000000) (12478523647287/12500000000000) (99828189208303/100000000000000) (6228523647287/6250000000000) (49828189208303/50000000000000) (64710067113/781250000000) (8282888592629/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/262144) = (10869/131072) by norm_num] at h7
  have h8 := trig_dbl (10869/131072) (6228523647287/6250000000000) (49828189208303/50000000000000) (64710067113/781250000000) (8282888592629/100000000000000) (49656968735761/50000000000000) (49656968795569/50000000000000) (24656968735761/25000000000000) (24656968795569/25000000000000) (3301770717027/20000000000000) (16508853599393/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/131072) = (10869/65536) by norm_num] at h8
  have h9 := trig_dbl (10869/65536) (24656968735761/25000000000000) (24656968795569/25000000000000) (3301770717027/20000000000000) (16508853599393/100000000000000) (97274577157807/100000000000000) (97274577629707/100000000000000) (47274577157807/50000000000000) (47274577629707/50000000000000) (16282331468477/50000000000000) (32564663044069/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/65536) = (10869/32768) by norm_num] at h9
  have h10 := trig_dbl (10869/32768) (47274577157807/50000000000000) (47274577629707/50000000000000) (16282331468477/50000000000000) (32564663044069/100000000000000) (89395425817977/100000000000000) (349200889073/390625000000) (39395425817977/50000000000000) (153888389073/195312500000) (1539480670631/2500000000000) (15394806910621/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/32768) = (10869/16384) by norm_num] at h10
  have h11 := trig_dbl (10869/16384) (39395425817977/50000000000000) (153888389073/195312500000) (1539480670631/2500000000000) (15394806910621/25000000000000) (62079983015189/100000000000000) (31039994319973/50000000000000) (12079983015189/50000000000000) (6039994319973/25000000000000) (24259398623221/25000000000000) (97037600176757/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/16384) = (10869/8192) by norm_num] at h11
  have h12 := trig_dbl (10869/8192) (12079983015189/50000000000000) (6039994319973/25000000000000) (24259398623221/25000000000000) (97037600176757/100000000000000) (583703958589/10000000000000) (5837045021649/100000000000000) (-4416296041411/5000000000000) (-44162954978351/50000000000000) (46888499732353/100000000000000) (23444262155657/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10869/8192) = (10869/4096) by norm_num] at h12
  exact h12

theorem cs_35 : ((-44656413949971/50000000000000) ≤ Real.cos (10957/4096) ∧ Real.cos (10957/4096) ≤ (-44656408777881/50000000000000)) ∧ ((44980201804637/100000000000000) ≤ Real.sin (10957/4096) ∧ Real.sin (10957/4096) ≤ (44980226213663/100000000000000)) := by
  have h0 := trig_base (10957/16777216) (24999994668449/25000000000000) (99999978673799/100000000000000) (16327201159/25000000000000) (65308804639/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10957/16777216) (24999994668449/25000000000000) (99999978673799/100000000000000) (16327201159/25000000000000) (65308804639/100000000000000) (24999989336899/25000000000000) (99999957347603/100000000000000) (12499989336899/12500000000000) (49999957347603/50000000000000) (16327197677/12500000000000) (130617581423/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/16777216) = (10957/8388608) by norm_num] at h1
  have h2 := trig_dbl (10957/8388608) (12499989336899/12500000000000) (49999957347603/50000000000000) (16327197677/12500000000000) (130617581423/100000000000000) (12499978673807/12500000000000) (19999965878097/20000000000000) (6249978673807/6250000000000) (9999965878097/10000000000000) (52246987997/20000000000000) (13061747/5000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/8388608) = (10957/4194304) by norm_num] at h2
  have h3 := trig_dbl (10957/4194304) (6249978673807/6250000000000) (9999965878097/10000000000000) (52246987997/20000000000000) (13061747/5000000000) (24999829390747/25000000000000) (19999863512621/20000000000000) (12499829390747/12500000000000) (9999863512621/10000000000000) (522468097203/100000000000000) (261234048617/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/4194304) = (10957/2097152) by norm_num] at h3
  have h4 := trig_dbl (10957/2097152) (12499829390747/12500000000000) (9999863512621/10000000000000) (522468097203/100000000000000) (261234048617/50000000000000) (4999863513529/5000000000000) (99997270271049/100000000000000) (2499863513529/2500000000000) (49997270271049/50000000000000) (1044921932343/100000000000000) (130615241551/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/2097152) = (10957/1048576) by norm_num] at h4
  have h5 := trig_dbl (10957/1048576) (2499863513529/2500000000000) (49997270271049/50000000000000) (1044921932343/100000000000000) (130615241551/12500000000000) (12498635172547/12500000000000) (99989081382253/100000000000000) (6248635172547/6250000000000) (49989081382253/50000000000000) (52243244263/2500000000000) (208972977067/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/1048576) = (10957/524288) by norm_num] at h5
  have h6 := trig_dbl (10957/524288) (6248635172547/6250000000000) (49989081382253/50000000000000) (52243244263/2500000000000) (208972977067/10000000000000) (49978165145077/50000000000000) (99956330297661/100000000000000) (24978165145077/25000000000000) (49956330297661/50000000000000) (208927343123/5000000000000) (2089273431459/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/524288) = (10957/262144) by norm_num] at h6
  have h7 := trig_dbl (10957/262144) (24978165145077/25000000000000) (49956330297661/50000000000000) (208927343123/5000000000000) (2089273431459/50000000000000) (49912698721179/50000000000000) (99825397472361/100000000000000) (24912698721179/25000000000000) (49825397472361/50000000000000) (8349794687757/100000000000000) (1043724336241/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/262144) = (10957/131072) by norm_num] at h7
  have h8 := trig_dbl (10957/131072) (24912698721179/25000000000000) (49825397472361/50000000000000) (8349794687757/100000000000000) (1043724336241/12500000000000) (99302809211557/100000000000000) (99302809331151/100000000000000) (49302809211557/50000000000000) (49302809331151/50000000000000) (16641273555183/100000000000000) (16641273569531/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/131072) = (10957/65536) by norm_num] at h8
  have h9 := trig_dbl (10957/65536) (49302809211557/50000000000000) (49302809331151/50000000000000) (16641273555183/100000000000000) (16641273569531/100000000000000) (97230679846047/100000000000000) (48615340158877/50000000000000) (47230679846047/50000000000000) (23615340158877/25000000000000) (1640923070257/5000000000000) (6563692302609/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/65536) = (10957/32768) by norm_num] at h9
  have h10 := trig_dbl (10957/32768) (47230679846047/50000000000000) (23615340158877/25000000000000) (1640923070257/5000000000000) (6563692302609/20000000000000) (89229484748791/100000000000000) (22307371632779/25000000000000) (39229484748791/50000000000000) (9807371632779/12500000000000) (775019121833/1250000000000) (31000765284863/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/32768) = (10957/16384) by norm_num] at h10
  have h11 := trig_dbl (10957/16384) (39229484748791/50000000000000) (9807371632779/12500000000000) (775019121833/1250000000000) (31000765284863/50000000000000) (2462323957849/4000000000000) (61558104539801/100000000000000) (462323957849/2000000000000) (11558104539801/50000000000000) (97291522623901/100000000000000) (48645764167873/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/16384) = (10957/8192) by norm_num] at h11
  have h12 := trig_dbl (10957/8192) (462323957849/2000000000000) (11558104539801/50000000000000) (97291522623901/100000000000000) (48645764167873/50000000000000) (5343586050029/100000000000000) (5343591222119/100000000000000) (-44656413949971/50000000000000) (-44656408777881/50000000000000) (44980201804637/100000000000000) (44980226213663/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10957/8192) = (10957/4096) by norm_num] at h12
  exact h12

theorem cs_36 : ((-22206124741601/25000000000000) ≤ Real.cos (10913/4096) ∧ Real.cos (10913/4096) ≤ (-44412244182651/50000000000000)) ∧ ((45937001791149/100000000000000) ≤ Real.sin (10913/4096) ∧ Real.sin (10913/4096) ≤ (2296851313567/5000000000000)) := by
  have h0 := trig_base (10913/16777216) (99999978844731/100000000000000) (49999989422367/50000000000000) (13009308851/20000000000000) (32523272129/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10913/16777216) (99999978844731/100000000000000) (49999989422367/50000000000000) (13009308851/20000000000000) (32523272129/50000000000000) (49999978844733/50000000000000) (99999957689473/100000000000000) (24999978844733/25000000000000) (49999957689473/50000000000000) (32523265247/25000000000000) (26018612199/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/16777216) = (10913/8388608) by norm_num] at h1
  have h2 := trig_dbl (10913/8388608) (24999978844733/25000000000000) (49999957689473/50000000000000) (32523265247/25000000000000) (26018612199/20000000000000) (19999966151587/20000000000000) (24999957689491/25000000000000) (9999966151587/10000000000000) (12499957689491/12500000000000) (260185901803/100000000000000) (130092950909/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/8388608) = (10913/4194304) by norm_num] at h2
  have h3 := trig_dbl (10913/4194304) (9999966151587/10000000000000) (12499957689491/12500000000000) (260185901803/100000000000000) (130092950909/50000000000000) (19999864606577/20000000000000) (49999661516501/50000000000000) (9999864606577/10000000000000) (24999661516501/25000000000000) (52037004223/10000000000000) (520370042261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/4194304) = (10913/2097152) by norm_num] at h3
  have h4 := trig_dbl (10913/2097152) (9999864606577/10000000000000) (24999661516501/25000000000000) (52037004223/10000000000000) (520370042261/100000000000000) (99997292149871/100000000000000) (4999864607517/5000000000000) (49997292149871/50000000000000) (2499864607517/2500000000000) (1040725993523/100000000000000) (1040725993589/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/2097152) = (10913/1048576) by norm_num] at h4
  have h5 := trig_dbl (10913/1048576) (49997292149871/50000000000000) (2499864607517/2500000000000) (1040725993523/100000000000000) (1040725993589/100000000000000) (49994584446391/50000000000000) (49994584447329/50000000000000) (24994584446391/25000000000000) (24994584447329/25000000000000) (416267852369/20000000000000) (2081339261997/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/1048576) = (10913/524288) by norm_num] at h5
  have h6 := trig_dbl (10913/524288) (24994584446391/25000000000000) (24994584447329/25000000000000) (416267852369/20000000000000) (2081339261997/100000000000000) (99956680263643/100000000000000) (49978340135573/50000000000000) (49956680263643/50000000000000) (24978340135573/25000000000000) (4161776795341/100000000000000) (4161776795803/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/524288) = (10913/262144) by norm_num] at h6
  have h7 := trig_dbl (10913/262144) (49956680263643/50000000000000) (24978340135573/25000000000000) (4161776795341/100000000000000) (4161776795803/100000000000000) (49913398059277/50000000000000) (99826796148541/100000000000000) (24913398059277/25000000000000) (49826796148541/50000000000000) (8316342107739/100000000000000) (8316342109913/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/262144) = (10913/131072) by norm_num] at h7
  have h8 := trig_dbl (10913/131072) (24913398059277/25000000000000) (49826796148541/50000000000000) (8316342107739/100000000000000) (8316342109913/100000000000000) (99308384457597/100000000000000) (99308384577131/100000000000000) (49308384457597/50000000000000) (49308384577131/50000000000000) (8287533653089/50000000000000) (16575067320487/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/131072) = (10913/65536) by norm_num] at h8
  have h9 := trig_dbl (10913/65536) (49308384457597/50000000000000) (49308384577131/50000000000000) (8287533653089/50000000000000) (16575067320487/100000000000000) (97252671112727/100000000000000) (97252671584251/100000000000000) (47252671112727/50000000000000) (47252671584251/50000000000000) (16345795822871/50000000000000) (32691591753217/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/65536) = (10913/32768) by norm_num] at h9
  have h10 := trig_dbl (10913/32768) (47252671112727/50000000000000) (47252671584251/50000000000000) (16345795822871/50000000000000) (32691591753217/100000000000000) (89312597091501/100000000000000) (22328149718491/25000000000000) (39312597091501/50000000000000) (9828149718491/12500000000000) (7723825140939/12500000000000) (61790601947247/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/32768) = (10913/16384) by norm_num] at h10
  have h11 := trig_dbl (10913/16384) (39312597091501/50000000000000) (9828149718491/12500000000000) (7723825140939/12500000000000) (61790601947247/100000000000000) (61819211603147/100000000000000) (3863701075563/6250000000000) (11819211603147/50000000000000) (738701075563/3125000000000) (97165960246701/100000000000000) (97165965941317/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/16384) = (10913/8192) by norm_num] at h11
  have h12 := trig_dbl (10913/8192) (11819211603147/50000000000000) (738701075563/3125000000000) (97165960246701/100000000000000) (97165965941317/100000000000000) (2793875258399/50000000000000) (5587755817349/100000000000000) (-22206124741601/25000000000000) (-44412244182651/50000000000000) (45937001791149/100000000000000) (2296851313567/5000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10913/8192) = (10913/4096) by norm_num] at h12
  exact h12

theorem cs_37 : ((-45134510551571/50000000000000) ≤ Real.cos (5523/2048) ∧ Real.cos (5523/2048) ≤ (-45134505643119/50000000000000)) ∧ ((43029102227179/100000000000000) ≤ Real.sin (5523/2048) ∧ Real.sin (5523/2048) ≤ (43029126464557/100000000000000)) := by
  have h0 := trig_base (5523/8388608) (49999989162969/50000000000000) (99999978325941/100000000000000) (65839285861/100000000000000) (8229910733/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5523/8388608) (49999989162969/50000000000000) (99999978325941/100000000000000) (65839285861/100000000000000) (8229910733/12500000000000) (2499998916297/2500000000000) (99999956651887/100000000000000) (1249998916297/1250000000000) (49999956651887/50000000000000) (131678543181/100000000000000) (32919635797/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/8388608) = (5523/4194304) by norm_num] at h1
  have h2 := trig_dbl (5523/4194304) (1249998916297/1250000000000) (49999956651887/50000000000000) (131678543181/100000000000000) (32919635797/25000000000000) (19999965321519/20000000000000) (12499978325953/12500000000000) (9999965321519/10000000000000) (6249978325953/6250000000000) (263356858041/100000000000000) (32919607257/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/4194304) = (5523/2097152) by norm_num] at h2
  have h3 := trig_dbl (5523/2097152) (9999965321519/10000000000000) (6249978325953/6250000000000) (263356858041/100000000000000) (32919607257/12500000000000) (49999653215791/50000000000000) (99999306431699/100000000000000) (24999653215791/25000000000000) (49999306431699/50000000000000) (263355944759/50000000000000) (10534237791/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/2097152) = (5523/1048576) by norm_num] at h3
  have h4 := trig_dbl (5523/1048576) (24999653215791/25000000000000) (49999306431699/50000000000000) (263355944759/50000000000000) (10534237791/2000000000000) (99997225745569/100000000000000) (49998612873019/50000000000000) (49997225745569/50000000000000) (24998612873019/25000000000000) (526704583303/50000000000000) (526704583337/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/1048576) = (5523/524288) by norm_num] at h4
  have h5 := trig_dbl (5523/524288) (49997225745569/50000000000000) (24998612873019/25000000000000) (526704583303/50000000000000) (526704583337/50000000000000) (19997780658027/20000000000000) (24997225823003/25000000000000) (9997780658027/10000000000000) (12497225823003/12500000000000) (210670143621/10000000000000) (1053350718183/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/524288) = (5523/262144) by norm_num] at h5
  have h6 := trig_dbl (5523/262144) (9997780658027/10000000000000) (12497225823003/12500000000000) (210670143621/10000000000000) (1053350718183/50000000000000) (49977809043009/50000000000000) (49977809046763/50000000000000) (24977809043009/25000000000000) (24977809046763/25000000000000) (842493554847/20000000000000) (2106233887353/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/262144) = (5523/131072) by norm_num] at h6
  have h7 := trig_dbl (5523/131072) (24977809043009/25000000000000) (24977809046763/25000000000000) (842493554847/20000000000000) (2106233887353/50000000000000) (99822551134243/100000000000000) (99822551164249/100000000000000) (49822551134243/50000000000000) (49822551164249/50000000000000) (8417457253173/100000000000000) (420872862769/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/131072) = (5523/65536) by norm_num] at h7
  have h8 := trig_dbl (5523/65536) (49822551134243/50000000000000) (49822551164249/50000000000000) (8417457253173/100000000000000) (420872862769/5000000000000) (9929146406097/10000000000000) (99291464180569/100000000000000) (4929146406097/5000000000000) (49291464180569/50000000000000) (838758388833/5000000000000) (8387583895581/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/65536) = (5523/32768) by norm_num] at h8
  have h9 := trig_dbl (5523/32768) (4929146406097/5000000000000) (49291464180569/50000000000000) (838758388833/5000000000000) (8387583895581/50000000000000) (19437187434191/20000000000000) (97185937642573/100000000000000) (9437187434191/10000000000000) (47185937642573/50000000000000) (33074903183199/100000000000000) (8268725823011/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/32768) = (5523/16384) by norm_num] at h9
  have h10 := trig_dbl (5523/16384) (9437187434191/10000000000000) (47185937642573/50000000000000) (33074903183199/100000000000000) (8268725823011/25000000000000) (22265126667013/25000000000000) (2783140889011/3125000000000) (9765126667013/12500000000000) (1220640889011/1562500000000) (62426812141513/100000000000000) (62426812970901/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/16384) = (5523/8192) by norm_num] at h10
  have h11 := trig_dbl (5523/8192) (9765126667013/12500000000000) (1220640889011/1562500000000) (62426812141513/100000000000000) (62426812970901/100000000000000) (61028927246597/100000000000000) (7628616601219/12500000000000) (11028927246597/50000000000000) (1378616601219/6250000000000) (97536916476751/100000000000000) (97536922218143/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/8192) = (5523/4096) by norm_num] at h11
  have h12 := trig_dbl (5523/4096) (11028927246597/50000000000000) (1378616601219/6250000000000) (97536916476751/100000000000000) (97536922218143/100000000000000) (4865489448429/100000000000000) (4865494356881/100000000000000) (-45134510551571/50000000000000) (-45134505643119/50000000000000) (43029102227179/100000000000000) (43029126464557/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5523/4096) = (5523/2048) by norm_num] at h12
  exact h12

theorem cs_38 : ((-11397825006051/12500000000000) ≤ Real.cos (11135/4096) ∧ Real.cos (11135/4096) ≤ (-45591295378609/50000000000000)) ∧ ((20528840712641/50000000000000) ≤ Real.sin (11135/4096) ∧ Real.sin (11135/4096) ≤ (41057705479753/100000000000000)) := by
  have h0 := trig_base (11135/16777216) (19999995595053/20000000000000) (24999994493817/25000000000000) (66369767083/100000000000000) (33184883543/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11135/16777216) (19999995595053/20000000000000) (24999994493817/25000000000000) (66369767083/100000000000000) (33184883543/50000000000000) (49999977975267/50000000000000) (99999955950541/100000000000000) (24999977975267/25000000000000) (49999955950541/50000000000000) (13273950493/10000000000000) (132739504937/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/16777216) = (11135/8388608) by norm_num] at h1
  have h2 := trig_dbl (11135/8388608) (24999977975267/25000000000000) (49999955950541/50000000000000) (13273950493/10000000000000) (132739504937/100000000000000) (99999823802213/100000000000000) (49999911901121/50000000000000) (49999823802213/50000000000000) (24999911901121/25000000000000) (10619151039/4000000000000) (26547877599/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/8388608) = (11135/4194304) by norm_num] at h2
  have h3 := trig_dbl (11135/4194304) (49999823802213/50000000000000) (24999911901121/25000000000000) (10619151039/4000000000000) (26547877599/10000000000000) (99999295210093/100000000000000) (9999929521021/10000000000000) (49999295210093/50000000000000) (4999929521021/5000000000000) (530955680879/100000000000000) (53095568091/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/4194304) = (11135/2097152) by norm_num] at h3
  have h4 := trig_dbl (11135/2097152) (49999295210093/50000000000000) (4999929521021/5000000000000) (530955680879/100000000000000) (53095568091/10000000000000) (99997180860241/100000000000000) (9999718086071/10000000000000) (49997180860241/50000000000000) (4999718086071/5000000000000) (1061896393269/100000000000000) (212379278667/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/2097152) = (11135/1048576) by norm_num] at h4
  have h5 := trig_dbl (11135/1048576) (49997180860241/50000000000000) (4999718086071/5000000000000) (1061896393269/100000000000000) (212379278667/20000000000000) (19997744751773/20000000000000) (49994361880371/50000000000000) (9997744751773/10000000000000) (24994361880371/25000000000000) (530918260291/25000000000000) (2123673041317/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/1048576) = (11135/524288) by norm_num] at h5
  have h6 := trig_dbl (11135/524288) (9997744751773/10000000000000) (24994361880371/25000000000000) (530918260291/25000000000000) (2123673041317/100000000000000) (24988725030401/25000000000000) (99954900129111/100000000000000) (12488725030401/12500000000000) (49954900129111/50000000000000) (849277640071/20000000000000) (2123194100411/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/524288) = (11135/262144) by norm_num] at h6
  have h7 := trig_dbl (11135/262144) (12488725030401/12500000000000) (49954900129111/50000000000000) (849277640071/20000000000000) (2123194100411/50000000000000) (99819681846377/100000000000000) (99819681876379/100000000000000) (49819681846377/50000000000000) (49819681876379/50000000000000) (8485115937051/100000000000000) (424255796963/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/262144) = (11135/131072) by norm_num] at h7
  have h8 := trig_dbl (11135/131072) (49819681846377/50000000000000) (49819681876379/50000000000000) (8485115937051/100000000000000) (424255796963/5000000000000) (99280027970969/100000000000000) (19856005618109/20000000000000) (49280027970969/50000000000000) (9856005618109/10000000000000) (845451552827/5000000000000) (8454515535563/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/131072) = (11135/65536) by norm_num] at h8
  have h9 := trig_dbl (11135/65536) (49280027970969/50000000000000) (9856005618109/10000000000000) (845451552827/5000000000000) (8454515535563/50000000000000) (97140846272779/100000000000000) (97140846744197/100000000000000) (47140846272779/50000000000000) (47140846744197/50000000000000) (3333110093713/10000000000000) (833277526169/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/65536) = (11135/32768) by norm_num] at h9
  have h10 := trig_dbl (11135/32768) (47140846272779/50000000000000) (47140846744197/50000000000000) (3333110093713/10000000000000) (833277526169/2500000000000) (88890375492551/100000000000000) (17778075454079/20000000000000) (38890375492551/50000000000000) (7778075454079/10000000000000) (62850252215189/100000000000000) (62850253050427/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/32768) = (11135/16384) by norm_num] at h10
  have h11 := trig_dbl (11135/16384) (38890375492551/50000000000000) (7778075454079/10000000000000) (62850252215189/100000000000000) (62850253050427/100000000000000) (3781153264879/6250000000000) (60498457769347/100000000000000) (656153264879/3125000000000) (10498457769347/50000000000000) (97770796338009/100000000000000) (97770802106837/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/16384) = (11135/8192) by norm_num] at h11
  have h12 := trig_dbl (11135/8192) (656153264879/3125000000000) (10498457769347/50000000000000) (97770796338009/100000000000000) (97770802106837/100000000000000) (1102174993949/25000000000000) (4408704621391/100000000000000) (-11397825006051/12500000000000) (-45591295378609/50000000000000) (20528840712641/50000000000000) (41057705479753/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11135/8192) = (11135/4096) by norm_num] at h12
  exact h12

theorem cs_39 : ((-45363016342153/50000000000000) ≤ Real.cos (5545/2048) ∧ Real.cos (5545/2048) ≤ (-11340752890893/12500000000000)) ∧ ((21028473257381/50000000000000) ≤ Real.sin (5545/2048) ∧ Real.sin (5545/2048) ≤ (1682278826567/4000000000000)) := by
  have h0 := trig_base (5545/8388608) (99999978152923/100000000000000) (49999989076463/50000000000000) (66101546241/100000000000000) (16525386561/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5545/8388608) (99999978152923/100000000000000) (49999989076463/50000000000000) (66101546241/100000000000000) (16525386561/25000000000000) (1999999126117/2000000000000) (99999956305857/100000000000000) (999999126117/1000000000000) (49999956305857/50000000000000) (132203063599/100000000000000) (66101531803/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/8388608) = (5545/4194304) by norm_num] at h1
  have h2 := trig_dbl (5545/4194304) (999999126117/1000000000000) (49999956305857/50000000000000) (132203063599/100000000000000) (66101531803/50000000000000) (24999956305869/25000000000000) (19999965044701/20000000000000) (12499956305869/12500000000000) (9999965044701/10000000000000) (264405896137/100000000000000) (264405896153/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/4194304) = (5545/2097152) by norm_num] at h2
  have h3 := trig_dbl (5545/2097152) (12499956305869/12500000000000) (9999965044701/10000000000000) (264405896137/100000000000000) (264405896153/100000000000000) (799994407161/800000000000) (49999650447621/50000000000000) (399994407161/400000000000) (24999650447621/25000000000000) (132202485949/25000000000000) (528809943829/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/2097152) = (5545/1048576) by norm_num] at h3
  have h4 := trig_dbl (5545/1048576) (399994407161/400000000000) (24999650447621/25000000000000) (132202485949/25000000000000) (528809943829/100000000000000) (99997203600049/100000000000000) (49998601800259/50000000000000) (49997203600049/50000000000000) (24998601800259/25000000000000) (1057605099847/100000000000000) (1057605099917/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/1048576) = (5545/524288) by norm_num] at h4
  have h5 := trig_dbl (5545/524288) (49997203600049/50000000000000) (24998601800259/25000000000000) (1057605099847/100000000000000) (1057605099917/100000000000000) (9998881471299/10000000000000) (99988814714867/100000000000000) (4998881471299/5000000000000) (49988814714867/50000000000000) (105754595011/5000000000000) (105754595019/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/524288) = (5545/262144) by norm_num] at h5
  have h6 := trig_dbl (5545/262144) (4998881471299/5000000000000) (49988814714867/50000000000000) (105754595011/5000000000000) (105754595019/5000000000000) (19991052771277/20000000000000) (99955263863893/100000000000000) (9991052771277/10000000000000) (49955263863893/50000000000000) (4229237484041/100000000000000) (4229237484521/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/262144) = (5545/131072) by norm_num] at h6
  have h7 := trig_dbl (5545/131072) (9991052771277/10000000000000) (49955263863893/50000000000000) (4229237484041/100000000000000) (4229237484521/100000000000000) (99821135478441/100000000000000) (99821135508447/100000000000000) (49821135478441/50000000000000) (49821135508447/50000000000000) (8450906977063/100000000000000) (8450906979293/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/131072) = (5545/65536) by norm_num] at h7
  have h8 := trig_dbl (5545/65536) (49821135478441/50000000000000) (49821135508447/50000000000000) (8450906977063/100000000000000) (8450906979293/100000000000000) (49642910807223/50000000000000) (49642910867021/50000000000000) (24642910807223/25000000000000) (24642910867021/25000000000000) (8420675628399/50000000000000) (8420675635693/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/65536) = (5545/32768) by norm_num] at h8
  have h9 := trig_dbl (5545/32768) (24642910807223/25000000000000) (24642910867021/25000000000000) (8420675628399/50000000000000) (8420675635693/50000000000000) (97163688488439/100000000000000) (97163688959991/100000000000000) (47163688488439/50000000000000) (47163688959991/50000000000000) (664031867031/2000000000000) (33201593460877/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/32768) = (5545/16384) by norm_num] at h9
  have h10 := trig_dbl (5545/16384) (47163688488439/50000000000000) (47163688959991/50000000000000) (664031867031/2000000000000) (33201593460877/100000000000000) (4448827023669/5000000000000) (5561033890787/6250000000000) (1948827023669/2500000000000) (2436033890787/3125000000000) (62636384246093/100000000000000) (12527277015719/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/16384) = (5545/8192) by norm_num] at h10
  have h11 := trig_dbl (5545/8192) (1948827023669/2500000000000) (2436033890787/3125000000000) (62636384246093/100000000000000) (12527277015719/20000000000000) (60766828290921/100000000000000) (15191708459681/25000000000000) (10766828290921/50000000000000) (2691708459681/12500000000000) (97653982626961/100000000000000) (4882699419131/5000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/8192) = (5545/4096) by norm_num] at h11
  have h12 := trig_dbl (5545/4096) (10766828290921/50000000000000) (2691708459681/12500000000000) (97653982626961/100000000000000) (4882699419131/5000000000000) (4636983657847/100000000000000) (1159247109107/25000000000000) (-45363016342153/50000000000000) (-11340752890893/12500000000000) (21028473257381/50000000000000) (1682278826567/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5545/4096) = (5545/2048) by norm_num] at h12
  exact h12

theorem cs_40 : ((-46021793373559/50000000000000) ≤ Real.cos (11223/4096) ∧ Real.cos (11223/4096) ≤ (-11505447246357/12500000000000)) ∧ ((39089358487991/100000000000000) ≤ Real.sin (11223/4096) ∧ Real.sin (11223/4096) ≤ (9772345589681/25000000000000)) := by
  have h0 := trig_base (11223/16777216) (49999988812883/50000000000000) (99999977625769/100000000000000) (66894287841/100000000000000) (16723571961/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11223/16777216) (49999988812883/50000000000000) (99999977625769/100000000000000) (66894287841/100000000000000) (16723571961/25000000000000) (99999955251537/100000000000000) (12499994406443/12500000000000) (49999955251537/50000000000000) (6249994406443/6250000000000) (133788545747/100000000000000) (66894272877/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/16777216) = (11223/8388608) by norm_num] at h1
  have h2 := trig_dbl (11223/8388608) (49999955251537/50000000000000) (6249994406443/6250000000000) (133788545747/100000000000000) (66894272877/50000000000000) (24999955251557/25000000000000) (99999821006257/100000000000000) (12499955251557/12500000000000) (49999821006257/50000000000000) (13378842601/5000000000000) (53515370407/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/8388608) = (11223/4194304) by norm_num] at h2
  have h3 := trig_dbl (11223/4194304) (12499955251557/12500000000000) (49999821006257/50000000000000) (13378842601/5000000000000) (53515370407/20000000000000) (99999284026193/100000000000000) (9999928402631/10000000000000) (49999284026193/50000000000000) (4999928402631/5000000000000) (16723493383/3125000000000) (535151788287/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/4194304) = (11223/2097152) by norm_num] at h3
  have h4 := trig_dbl (11223/2097152) (49999284026193/50000000000000) (4999928402631/5000000000000) (16723493383/3125000000000) (535151788287/100000000000000) (24999284031319/25000000000000) (19999427225149/20000000000000) (12499284031319/12500000000000) (9999427225149/10000000000000) (42811530013/4000000000000) (107028825039/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/2097152) = (11223/1048576) by norm_num] at h4
  have h5 := trig_dbl (11223/1048576) (12499284031319/12500000000000) (9999427225149/10000000000000) (42811530013/4000000000000) (107028825039/10000000000000) (3999541793167/4000000000000) (24997136207763/25000000000000) (1999541793167/2000000000000) (12497136207763/12500000000000) (2140453893791/100000000000000) (1070226946971/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/1048576) = (11223/524288) by norm_num] at h5
  have h6 := trig_dbl (11223/524288) (1999541793167/2000000000000) (12497136207763/12500000000000) (2140453893791/100000000000000) (1070226946971/50000000000000) (99954184565537/100000000000000) (24988546143261/25000000000000) (49954184565537/50000000000000) (12488546143261/12500000000000) (2139963508491/50000000000000) (855985403489/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/524288) = (11223/262144) by norm_num] at h6
  have h7 := trig_dbl (11223/262144) (49954184565537/50000000000000) (12488546143261/12500000000000) (2139963508491/50000000000000) (855985403489/20000000000000) (99816822224309/100000000000000) (9981682225431/10000000000000) (49816822224309/50000000000000) (4981682225431/5000000000000) (8552010565333/100000000000000) (1710402113509/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/262144) = (11223/131072) by norm_num] at h7
  have h8 := trig_dbl (11223/131072) (49816822224309/50000000000000) (4981682225431/5000000000000) (8552010565333/100000000000000) (1710402113509/20000000000000) (6204289441321/6250000000000) (99268631180701/100000000000000) (3079289441321/3125000000000) (49268631180701/50000000000000) (133135621873/781250000000) (3408271922883/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/131072) = (11223/65536) by norm_num] at h8
  have h9 := trig_dbl (11223/65536) (3079289441321/3125000000000) (49268631180701/50000000000000) (133135621873/781250000000) (3408271922883/20000000000000) (97095920265533/100000000000000) (48547960368399/50000000000000) (47095920265533/50000000000000) (23547960368399/25000000000000) (33584178355997/100000000000000) (33584178466413/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/65536) = (11223/32768) by norm_num] at h9
  have h10 := trig_dbl (11223/32768) (47095920265533/50000000000000) (23547960368399/25000000000000) (33584178355997/100000000000000) (33584178466413/100000000000000) (88721028226297/100000000000000) (88721030001871/100000000000000) (38721028226297/50000000000000) (38721030001871/50000000000000) (31633555720749/50000000000000) (63267112282587/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/32768) = (11223/16384) by norm_num] at h10
  have h11 := trig_dbl (11223/16384) (38721028226297/50000000000000) (38721030001871/50000000000000) (31633555720749/50000000000000) (63267112282587/100000000000000) (59972721076067/100000000000000) (7496590822029/12500000000000) (9972721076067/50000000000000) (1246590822029/6250000000000) (979907043169/1000000000000) (12248838764129/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/16384) = (11223/8192) by norm_num] at h11
  have h12 := trig_dbl (11223/8192) (9972721076067/50000000000000) (1246590822029/6250000000000) (979907043169/1000000000000) (12248838764129/12500000000000) (3978206626441/100000000000000) (994552753643/25000000000000) (-46021793373559/50000000000000) (-11505447246357/12500000000000) (39089358487991/100000000000000) (9772345589681/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11223/8192) = (11223/4096) by norm_num] at h12
  exact h12

theorem cs_41 : ((-46435572472369/50000000000000) ≤ Real.cos (707/256) ∧ Real.cos (707/256) ≤ (-464355683441/500000000000)) ∧ ((18540161161867/50000000000000) ≤ Real.sin (707/256) ∧ Real.sin (707/256) ≤ (18540172997433/50000000000000)) := by
  have h0 := trig_base (707/1048576) (49999988634749/50000000000000) (99999977269501/100000000000000) (3371238453/5000000000000) (67424769063/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (707/1048576) (49999988634749/50000000000000) (99999977269501/100000000000000) (3371238453/5000000000000) (67424769063/100000000000000) (99999954539001/100000000000000) (195312411209/195312500000) (49999954539001/50000000000000) (97656161209/97656250000) (33712376867/25000000000000) (5393980299/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/1048576) = (707/524288) by norm_num] at h1
  have h2 := trig_dbl (707/524288) (49999954539001/50000000000000) (97656161209/97656250000) (33712376867/25000000000000) (5393980299/4000000000000) (49999909078043/50000000000000) (19999963631223/20000000000000) (24999909078043/25000000000000) (9999963631223/10000000000000) (6742469243/2500000000000) (53939753947/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/524288) = (707/262144) by norm_num] at h2
  have h3 := trig_dbl (707/262144) (24999909078043/25000000000000) (9999963631223/10000000000000) (6742469243/2500000000000) (53939753947/20000000000000) (49999636312833/50000000000000) (99999272625783/100000000000000) (24999636312833/25000000000000) (49999272625783/50000000000000) (134848894429/25000000000000) (134848894437/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/262144) = (707/131072) by norm_num] at h3
  have h4 := trig_dbl (707/131072) (24999636312833/25000000000000) (49999272625783/50000000000000) (134848894429/25000000000000) (134848894437/25000000000000) (49998545261913/50000000000000) (19999418104859/20000000000000) (24998545261913/25000000000000) (9999418104859/10000000000000) (269693865433/25000000000000) (1078775461799/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/131072) = (707/65536) by norm_num] at h4
  have h5 := trig_dbl (707/65536) (24998545261913/25000000000000) (9999418104859/10000000000000) (269693865433/25000000000000) (1078775461799/100000000000000) (49994181216953/50000000000000) (49994181217891/50000000000000) (24994181216953/25000000000000) (24994181217891/25000000000000) (2157425376603/100000000000000) (2157425376759/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/65536) = (707/32768) by norm_num] at h5
  have h6 := trig_dbl (707/32768) (24994181216953/25000000000000) (24994181217891/25000000000000) (2157425376603/100000000000000) (2157425376759/100000000000000) (99953455152941/100000000000000) (19990691032089/20000000000000) (49953455152941/50000000000000) (9990691032089/10000000000000) (4313846465989/100000000000000) (134807702077/3125000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/32768) = (707/16384) by norm_num] at h6
  have h7 := trig_dbl (707/16384) (49953455152941/50000000000000) (9990691032089/10000000000000) (4313846465989/100000000000000) (134807702077/3125000000000) (3992556290747/4000000000000) (12476738412333/12500000000000) (1992556290747/2000000000000) (6226738412333/6250000000000) (4309830719509/50000000000000) (8619661441263/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/16384) = (707/8192) by norm_num] at h7
  have h8 := trig_dbl (707/8192) (1992556290747/2000000000000) (6226738412333/6250000000000) (4309830719509/50000000000000) (8619661441263/100000000000000) (49628507147443/50000000000000) (24814253603599/25000000000000) (24628507147443/25000000000000) (12314253603599/12500000000000) (2146895078053/12500000000000) (8587580319619/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/8192) = (707/4096) by norm_num] at h8
  have h9 := trig_dbl (707/4096) (24628507147443/25000000000000) (12314253603599/12500000000000) (2146895078053/12500000000000) (8587580319619/50000000000000) (12131267286233/12500000000000) (97050138760801/100000000000000) (5881267286233/6250000000000) (47050138760801/50000000000000) (4229985661971/12500000000000) (33839885407061/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/4096) = (707/2048) by norm_num] at h9
  have h10 := trig_dbl (707/2048) (5881267286233/6250000000000) (47050138760801/50000000000000) (4229985661971/12500000000000) (33839885407061/100000000000000) (88548620523813/100000000000000) (44274311148213/50000000000000) (38548620523813/50000000000000) (19274311148213/25000000000000) (1592171282879/2500000000000) (63686852162073/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/2048) = (707/1024) by norm_num] at h10
  have h11 := trig_dbl (707/1024) (38548620523813/50000000000000) (19274311148213/25000000000000) (1592171282879/2500000000000) (63686852162073/100000000000000) (59439845771557/100000000000000) (59439851238101/100000000000000) (9439845771557/50000000000000) (9439851238101/50000000000000) (12275201318523/12500000000000) (98201616369763/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/1024) = (707/512) by norm_num] at h11
  have h12 := trig_dbl (707/512) (9439845771557/50000000000000) (9439851238101/50000000000000) (12275201318523/12500000000000) (98201616369763/100000000000000) (3564427527631/100000000000000) (35644316559/1000000000000) (-46435572472369/50000000000000) (-464355683441/500000000000) (18540161161867/50000000000000) (18540172997433/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(707/512) = (707/256) by norm_num] at h12
  exact h12

theorem cs_42 : ((-46233735815161/50000000000000) ≤ Real.cos (2817/1024) ∧ Real.cos (2817/1024) ≤ (-46233731557811/50000000000000)) ∧ ((9518949905183/25000000000000) ≤ Real.sin (2817/1024) ∧ Real.sin (2817/1024) ≤ (118986948113/312500000000)) := by
  have h0 := trig_base (2817/4194304) (49999988722991/50000000000000) (19999995489197/20000000000000) (33581254341/50000000000000) (13432501737/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2817/4194304) (49999988722991/50000000000000) (19999995489197/20000000000000) (33581254341/50000000000000) (13432501737/20000000000000) (99999954891969/100000000000000) (12499994361497/12500000000000) (49999954891969/50000000000000) (6249994361497/6250000000000) (33581246767/25000000000000) (5372999483/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/4194304) = (2817/2097152) by norm_num] at h1
  have h2 := trig_dbl (2817/2097152) (49999954891969/50000000000000) (6249994361497/6250000000000) (33581246767/25000000000000) (5372999483/4000000000000) (99999819567957/100000000000000) (49999909783993/50000000000000) (49999819567957/50000000000000) (24999909783993/25000000000000) (26864973177/10000000000000) (53729946357/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/2097152) = (2817/1048576) by norm_num] at h2
  have h3 := trig_dbl (2817/1048576) (49999819567957/50000000000000) (24999909783993/25000000000000) (26864973177/10000000000000) (53729946357/20000000000000) (9999927827313/10000000000000) (99999278273247/100000000000000) (4999927827313/5000000000000) (49999278273247/50000000000000) (537297524619/100000000000000) (10745950493/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/1048576) = (2817/524288) by norm_num] at h3
  have h4 := trig_dbl (2817/524288) (4999927827313/5000000000000) (49999278273247/50000000000000) (537297524619/100000000000000) (10745950493/2000000000000) (19999422622671/20000000000000) (3124909784807/3125000000000) (9999422622671/10000000000000) (1562409784807/1562500000000) (214915907591/20000000000000) (1074579538021/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/524288) = (2817/262144) by norm_num] at h4
  have h5 := trig_dbl (2817/262144) (9999422622671/10000000000000) (1562409784807/1562500000000) (214915907591/20000000000000) (1074579538021/100000000000000) (3124639149587/3125000000000) (99988452788661/100000000000000) (1562139149587/1562500000000) (49988452788661/50000000000000) (2149034988337/100000000000000) (214903498849/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/262144) = (2817/131072) by norm_num] at h5
  have h6 := trig_dbl (2817/131072) (1562139149587/1562500000000) (49988452788661/50000000000000) (2149034988337/100000000000000) (214903498849/10000000000000) (99953816480661/100000000000000) (12494227061021/12500000000000) (49953816480661/50000000000000) (6244227061021/6250000000000) (859415472413/20000000000000) (4297077362533/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/131072) = (2817/65536) by norm_num] at h6
  have h7 := trig_dbl (2817/65536) (49953816480661/50000000000000) (6244227061021/6250000000000) (859415472413/20000000000000) (4297077362533/100000000000000) (49907675619671/50000000000000) (99815351269343/100000000000000) (24907675619671/25000000000000) (49815351269343/50000000000000) (8586216557911/100000000000000) (4293108280069/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/65536) = (2817/32768) by norm_num] at h7
  have h8 := trig_dbl (2817/32768) (24907675619671/25000000000000) (49815351269343/50000000000000) (8586216557911/100000000000000) (4293108280069/50000000000000) (2481569219099/2500000000000) (49631384441761/50000000000000) (1231569219099/1250000000000) (24631384441761/25000000000000) (684360629839/4000000000000) (17109015760717/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/32768) = (2817/16384) by norm_num] at h8
  have h9 := trig_dbl (2817/16384) (1231569219099/1250000000000) (24631384441761/25000000000000) (684360629839/4000000000000) (17109015760717/100000000000000) (19414563090331/20000000000000) (97072815922853/100000000000000) (9414563090331/10000000000000) (47072815922853/50000000000000) (8428374864729/25000000000000) (3371349956979/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/16384) = (2817/8192) by norm_num] at h9
  have h10 := trig_dbl (2817/8192) (9414563090331/10000000000000) (47072815922853/50000000000000) (8428374864729/25000000000000) (3371349956979/10000000000000) (44316999090911/50000000000000) (88633999956273/100000000000000) (19316999090911/25000000000000) (38633999956273/50000000000000) (1586989338259/2500000000000) (63479574374557/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/8192) = (2817/4096) by norm_num] at h10
  have h11 := trig_dbl (2817/4096) (19316999090911/25000000000000) (38633999956273/50000000000000) (1586989338259/2500000000000) (63479574374557/100000000000000) (59703432620521/100000000000000) (59703438104853/100000000000000) (9703432620521/50000000000000) (9703438104853/50000000000000) (9809878913419/10000000000000) (19619758988887/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/4096) = (2817/2048) by norm_num] at h11
  have h12 := trig_dbl (2817/2048) (9703432620521/50000000000000) (9703438104853/50000000000000) (9809878913419/10000000000000) (19619758988887/20000000000000) (3766264184839/100000000000000) (3766268442189/100000000000000) (-46233735815161/50000000000000) (-46233731557811/50000000000000) (9518949905183/25000000000000) (118986948113/312500000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2817/2048) = (2817/1024) by norm_num] at h12
  exact h12

theorem cs_43 : ((-1097568325509/1250000000000) ≤ Real.cos (1353/512) ∧ Real.cos (1353/512) ≤ (-5487840931267/6250000000000)) ∧ ((23928016525587/50000000000000) ≤ Real.sin (1353/512) ∧ Real.sin (1353/512) ≤ (9571211542053/20000000000000)) := by
  have h0 := trig_base (1353/2097152) (3124999349637/3125000000000) (99999979188387/100000000000000) (16129015757/25000000000000) (64516063031/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1353/2097152) (3124999349637/3125000000000) (99999979188387/100000000000000) (16129015757/25000000000000) (64516063031/100000000000000) (24999989594193/25000000000000) (99999958376779/100000000000000) (12499989594193/12500000000000) (49999958376779/50000000000000) (64516049601/50000000000000) (129032099209/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/2097152) = (1353/1048576) by norm_num] at h1
  have h2 := trig_dbl (1353/1048576) (12499989594193/12500000000000) (49999958376779/50000000000000) (64516049601/50000000000000) (129032099209/100000000000000) (99999833507157/100000000000000) (49999916753593/50000000000000) (49999833507157/50000000000000) (24999916753593/25000000000000) (129031991787/50000000000000) (258063983589/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/1048576) = (1353/524288) by norm_num] at h2
  have h3 := trig_dbl (1353/524288) (49999833507157/50000000000000) (24999916753593/25000000000000) (129031991787/50000000000000) (258063983589/100000000000000) (12499916753717/12500000000000) (99999334029853/100000000000000) (6249916753717/6250000000000) (49999334029853/50000000000000) (103225249703/20000000000000) (516126248547/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/524288) = (1353/262144) by norm_num] at h3
  have h4 := trig_dbl (1353/262144) (6249916753717/6250000000000) (49999334029853/50000000000000) (103225249703/20000000000000) (516126248547/100000000000000) (24999334034171/25000000000000) (99997336137153/100000000000000) (12499334034171/12500000000000) (49997336137153/50000000000000) (25805968701/2500000000000) (258059687027/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/262144) = (1353/131072) by norm_num] at h4
  have h5 := trig_dbl (1353/131072) (12499334034171/12500000000000) (49997336137153/50000000000000) (25805968701/2500000000000) (258059687027/25000000000000) (49994672415291/50000000000000) (99989344832459/100000000000000) (24994672415291/25000000000000) (49989344832459/50000000000000) (1032183753181/50000000000000) (1032183753259/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/131072) = (1353/65536) by norm_num] at h5
  have h6 := trig_dbl (1353/65536) (24994672415291/25000000000000) (49989344832459/50000000000000) (1032183753181/50000000000000) (1032183753259/50000000000000) (99957383863633/100000000000000) (4997869193557/5000000000000) (49957383863633/50000000000000) (2497869193557/2500000000000) (4127855165303/100000000000000) (4127855165771/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/65536) = (1353/32768) by norm_num] at h6
  have h7 := trig_dbl (1353/32768) (49957383863633/50000000000000) (2497869193557/2500000000000) (4127855165303/100000000000000) (4127855165771/100000000000000) (19965921619987/20000000000000) (49914804064969/50000000000000) (9965921619987/10000000000000) (24914804064969/25000000000000) (412433690053/5000000000000) (2062168450809/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/32768) = (1353/16384) by norm_num] at h7
  have h8 := trig_dbl (1353/16384) (9965921619987/10000000000000) (24914804064969/25000000000000) (412433690053/5000000000000) (2062168450809/25000000000000) (24829898433931/25000000000000) (3103737307979/3125000000000) (12329898433931/12500000000000) (1541237307979/1562500000000) (411028182851/2500000000000) (8220563664139/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/16384) = (1353/8192) by norm_num] at h8
  have h9 := trig_dbl (1353/8192) (12329898433931/12500000000000) (1541237307979/1562500000000) (411028182851/2500000000000) (8220563664139/50000000000000) (48648446525137/50000000000000) (97296893522181/100000000000000) (23648446525137/25000000000000) (47296893522181/50000000000000) (3243478878743/10000000000000) (32434788894177/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/8192) = (1353/4096) by norm_num] at h9
  have h10 := trig_dbl (1353/4096) (23648446525137/25000000000000) (47296893522181/50000000000000) (3243478878743/10000000000000) (32434788894177/100000000000000) (44739921844181/50000000000000) (44739922736971/50000000000000) (19739921844181/25000000000000) (19739922736971/25000000000000) (15340647363873/25000000000000) (61362590269693/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/4096) = (1353/2048) by norm_num] at h10
  have h11 := trig_dbl (1353/2048) (19739921844181/25000000000000) (19739922736971/25000000000000) (15340647363873/25000000000000) (61362590269693/100000000000000) (62346322306299/100000000000000) (31173163972927/50000000000000) (12346322306299/50000000000000) (6173163972927/25000000000000) (48451708800319/50000000000000) (24225855817283/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/2048) = (1353/1024) by norm_num] at h11
  have h12 := trig_dbl (1353/1024) (12346322306299/50000000000000) (6173163972927/25000000000000) (48451708800319/50000000000000) (24225855817283/25000000000000) (152431674491/2500000000000) (762159068733/12500000000000) (-1097568325509/1250000000000) (-5487840931267/6250000000000) (23928016525587/50000000000000) (9571211542053/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1353/1024) = (1353/512) by norm_num] at h12
  exact h12

theorem cs_44 : ((-286307433577/312500000000) ≤ Real.cos (11179/4096) ∧ Real.cos (11179/4096) ≤ (-9161836971123/10000000000000)) ∧ ((4007583411859/10000000000000) ≤ Real.sin (11179/4096) ∧ Real.sin (11179/4096) ≤ (8015171616481/20000000000000)) := by
  have h0 := trig_base (11179/16777216) (4999998890043/5000000000000) (99999977800863/100000000000000) (33316013731/50000000000000) (13326405493/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11179/16777216) (4999998890043/5000000000000) (99999977800863/100000000000000) (33316013731/50000000000000) (13326405493/20000000000000) (24999988900431/25000000000000) (99999955601731/100000000000000) (12499988900431/12500000000000) (49999955601731/50000000000000) (6663201267/5000000000000) (133264025347/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/16777216) = (11179/8388608) by norm_num] at h1
  have h2 := trig_dbl (11179/8388608) (12499988900431/12500000000000) (49999955601731/50000000000000) (6663201267/5000000000000) (133264025347/100000000000000) (49999911203487/50000000000000) (99999822407003/100000000000000) (24999911203487/25000000000000) (49999822407003/50000000000000) (66631953503/25000000000000) (266527814027/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/8388608) = (11179/4194304) by norm_num] at h2
  have h3 := trig_dbl (11179/4194304) (24999911203487/25000000000000) (49999822407003/50000000000000) (66631953503/25000000000000) (266527814027/100000000000000) (99999289629157/100000000000000) (49999644814637/50000000000000) (49999289629157/50000000000000) (24999644814637/25000000000000) (133263433671/25000000000000) (133263433679/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/4194304) = (11179/2097152) by norm_num] at h3
  have h4 := trig_dbl (11179/2097152) (49999289629157/50000000000000) (24999644814637/25000000000000) (133263433671/25000000000000) (133263433679/25000000000000) (99997158536813/100000000000000) (49998579268641/50000000000000) (49997158536813/50000000000000) (24998579268641/25000000000000) (533046161367/50000000000000) (533046161401/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/2097152) = (11179/1048576) by norm_num] at h4
  have h5 := trig_dbl (11179/1048576) (49997158536813/50000000000000) (24998579268641/25000000000000) (533046161367/50000000000000) (533046161401/50000000000000) (1562322413597/1562500000000) (19997726894417/20000000000000) (781072413597/781250000000) (9997726894417/10000000000000) (266507934373/12500000000000) (2132063475141/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/1048576) = (11179/524288) by norm_num] at h5
  have h6 := trig_dbl (11179/524288) (781072413597/781250000000) (9997726894417/10000000000000) (266507934373/12500000000000) (2132063475141/100000000000000) (49977271523921/50000000000000) (99954543055349/100000000000000) (24977271523921/25000000000000) (49954543055349/50000000000000) (426315766873/10000000000000) (852631533841/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/524288) = (11179/262144) by norm_num] at h6
  have h7 := trig_dbl (11179/262144) (24977271523921/25000000000000) (49954543055349/50000000000000) (426315766873/10000000000000) (852631533841/20000000000000) (99818254844747/100000000000000) (99818254874749/100000000000000) (49818254844747/50000000000000) (49818254874749/50000000000000) (2129640932823/25000000000000) (4259281866761/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/262144) = (11179/131072) by norm_num] at h7
  have h8 := trig_dbl (11179/131072) (49818254844747/50000000000000) (49818254874749/50000000000000) (2129640932823/25000000000000) (4259281866761/50000000000000) (49637170315523/50000000000000) (99274340750619/100000000000000) (24637170315523/25000000000000) (49274340750619/50000000000000) (4243799788767/25000000000000) (2121899896217/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/131072) = (11179/65536) by norm_num] at h8
  have h9 := trig_dbl (11179/65536) (24637170315523/25000000000000) (49274340750619/50000000000000) (4243799788767/25000000000000) (2121899896217/12500000000000) (48559212892487/50000000000000) (3884737050253/4000000000000) (23559212892487/25000000000000) (1884737050253/2000000000000) (16728834908933/50000000000000) (1045552185249/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/65536) = (11179/32768) by norm_num] at h9
  have h10 := trig_dbl (11179/32768) (23559212892487/25000000000000) (1884737050253/2000000000000) (16728834908933/50000000000000) (1045552185249/3125000000000) (22201460484541/25000000000000) (8880584371491/10000000000000) (9701460484541/12500000000000) (3880584371491/5000000000000) (63058909290051/100000000000000) (63058910128377/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/32768) = (11179/16384) by norm_num] at h10
  have h11 := trig_dbl (11179/16384) (9701460484541/12500000000000) (3880584371491/5000000000000) (63058909290051/100000000000000) (63058910128377/100000000000000) (6023573474119/10000000000000) (60235740257041/100000000000000) (1023573474119/5000000000000) (10235740257041/50000000000000) (97882162668109/100000000000000) (3915286738039/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/16384) = (11179/8192) by norm_num] at h11
  have h12 := trig_dbl (11179/8192) (1023573474119/5000000000000) (10235740257041/50000000000000) (97882162668109/100000000000000) (3915286738039/4000000000000) (26192566423/625000000000) (838163028877/20000000000000) (-286307433577/312500000000) (-9161836971123/10000000000000) (4007583411859/10000000000000) (8015171616481/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11179/8192) = (11179/4096) by norm_num] at h12
  exact h12

theorem cs_45 : ((-20216918268747/25000000000000) ≤ Real.cos (2573/1024) ∧ Real.cos (2573/1024) ≤ (-10108457333923/12500000000000)) ∧ ((29412663254243/50000000000000) ≤ Real.sin (2573/1024) ∧ Real.sin (2573/1024) ≤ (29412676022287/50000000000000)) := by
  have h0 := trig_base (2573/4194304) (24999995295973/25000000000000) (19999996236779/20000000000000) (30672548277/50000000000000) (15336274139/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2573/4194304) (24999995295973/25000000000000) (19999996236779/20000000000000) (30672548277/50000000000000) (15336274139/25000000000000) (99999962367787/100000000000000) (49999981183897/50000000000000) (49999962367787/50000000000000) (24999981183897/25000000000000) (61345085011/50000000000000) (122690170027/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/4194304) = (2573/2097152) by norm_num] at h1
  have h2 := trig_dbl (2573/2097152) (49999962367787/50000000000000) (24999981183897/25000000000000) (61345085011/50000000000000) (122690170027/100000000000000) (24999962367801/25000000000000) (99999849471233/100000000000000) (12499962367801/12500000000000) (49999849471233/50000000000000) (245380155359/100000000000000) (24538015537/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/2097152) = (2573/1048576) by norm_num] at h2
  have h3 := trig_dbl (2573/1048576) (12499962367801/12500000000000) (49999849471233/50000000000000) (245380155359/100000000000000) (24538015537/10000000000000) (49999698942861/50000000000000) (99999397885839/100000000000000) (24999698942861/25000000000000) (49999397885839/50000000000000) (245379416623/50000000000000) (49075883327/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/1048576) = (2573/524288) by norm_num] at h3
  have h4 := trig_dbl (2573/524288) (24999698942861/25000000000000) (49999397885839/50000000000000) (245379416623/50000000000000) (49075883327/10000000000000) (99997591557389/100000000000000) (49998795778929/50000000000000) (49997591557389/50000000000000) (24998795778929/25000000000000) (39260233871/4000000000000) (981505846827/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/524288) = (2573/262144) by norm_num] at h4
  have h5 := trig_dbl (2573/262144) (49997591557389/50000000000000) (24998795778929/25000000000000) (39260233871/4000000000000) (981505846827/100000000000000) (99990366461579/100000000000000) (3124698951983/3125000000000) (49990366461579/50000000000000) (1562198951983/1562500000000) (1962917137529/100000000000000) (1962917137653/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/262144) = (2573/131072) by norm_num] at h5
  have h6 := trig_dbl (2573/131072) (49990366461579/50000000000000) (1562198951983/1562500000000) (1962917137529/100000000000000) (1962917137653/100000000000000) (49980734779259/50000000000000) (49980734783013/50000000000000) (24980734779259/25000000000000) (24980734783013/25000000000000) (3925077881551/100000000000000) (3925077881947/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/131072) = (2573/65536) by norm_num] at h6
  have h7 := trig_dbl (2573/65536) (24980734779259/25000000000000) (24980734783013/25000000000000) (3925077881551/100000000000000) (3925077881947/100000000000000) (24961484404467/25000000000000) (49922968823939/50000000000000) (12461484404467/12500000000000) (24922968823939/25000000000000) (1961026590939/25000000000000) (245128323929/3125000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/65536) = (2573/32768) by norm_num] at h7
  have h8 := trig_dbl (2573/32768) (12461484404467/12500000000000) (24922968823939/25000000000000) (1961026590939/25000000000000) (245128323929/3125000000000) (3975387995207/4000000000000) (49692349999923/50000000000000) (1975387995207/2000000000000) (24692349999923/25000000000000) (3909968364757/25000000000000) (15639873472377/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/32768) = (2573/16384) by norm_num] at h8
  have h9 := trig_dbl (2573/16384) (1975387995207/2000000000000) (24692349999923/25000000000000) (3909968364757/25000000000000) (15639873472377/100000000000000) (48776971645099/50000000000000) (6097121485187/6250000000000) (23776971645099/25000000000000) (2972121485187/3125000000000) (386185228469/1250000000000) (7723704594689/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/16384) = (2573/8192) by norm_num] at h9
  have h10 := trig_dbl (2573/8192) (23776971645099/25000000000000) (2972121485187/3125000000000) (386185228469/1250000000000) (7723704594689/25000000000000) (45227550448947/50000000000000) (90455102696553/100000000000000) (20227550448947/25000000000000) (40455102696553/50000000000000) (29383408726603/50000000000000) (58766818230049/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/8192) = (2573/4096) by norm_num] at h10
  have h11 := trig_dbl (2573/4096) (20227550448947/25000000000000) (40455102696553/50000000000000) (29383408726603/50000000000000) (58766818230049/100000000000000) (65464607546351/100000000000000) (32732306683773/50000000000000) (15464607546351/50000000000000) (7732306683773/25000000000000) (47548350590351/50000000000000) (23774176666463/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/4096) = (2573/2048) by norm_num] at h11
  have h12 := trig_dbl (2573/2048) (15464607546351/50000000000000) (7732306683773/25000000000000) (47548350590351/50000000000000) (23774176666463/25000000000000) (4783081731253/50000000000000) (2391542666077/25000000000000) (-20216918268747/25000000000000) (-10108457333923/12500000000000) (29412663254243/50000000000000) (29412676022287/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/2048) = (2573/1024) by norm_num] at h12
  exact h12

theorem cs_46 : ((-8980159662103/10000000000000) ≤ Real.cos (5501/2048) ∧ Real.cos (5501/2048) ≤ (-8980158654481/10000000000000)) ∧ ((43996283854041/100000000000000) ≤ Real.sin (5501/2048) ∧ Real.sin (5501/2048) ≤ (21998154087401/50000000000000)) := by
  have h0 := trig_base (5501/8388608) (12499997312283/12500000000000) (99999978498267/100000000000000) (1639425637/2500000000000) (65577025483/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5501/8388608) (12499997312283/12500000000000) (99999978498267/100000000000000) (1639425637/2500000000000) (65577025483/100000000000000) (24999989249133/25000000000000) (99999956996539/100000000000000) (12499989249133/12500000000000) (49999956996539/50000000000000) (131154022759/100000000000000) (65577011383/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/8388608) = (5501/4194304) by norm_num] at h1
  have h2 := trig_dbl (5501/4194304) (12499989249133/12500000000000) (49999956996539/50000000000000) (131154022759/100000000000000) (65577011383/50000000000000) (99999827986201/100000000000000) (9999982798623/10000000000000) (49999827986201/50000000000000) (4999982798623/5000000000000) (131153909957/50000000000000) (262307819929/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/4194304) = (5501/2097152) by norm_num] at h2
  have h3 := trig_dbl (5501/2097152) (49999827986201/50000000000000) (4999982798623/5000000000000) (131153909957/50000000000000) (262307819929/100000000000000) (99999311945987/100000000000000) (12499913993263/12500000000000) (49999311945987/50000000000000) (6249913993263/6250000000000) (104922767001/20000000000000) (131153458759/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/2097152) = (5501/1048576) by norm_num] at h3
  have h4 := trig_dbl (5501/1048576) (49999311945987/50000000000000) (6249913993263/6250000000000) (104922767001/20000000000000) (131153458759/25000000000000) (24999311950721/25000000000000) (99997247803353/100000000000000) (12499311950721/12500000000000) (49997247803353/50000000000000) (1049213231503/100000000000000) (1049213231569/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/1048576) = (5501/524288) by norm_num] at h4
  have h5 := trig_dbl (5501/524288) (12499311950721/12500000000000) (49997247803353/50000000000000) (1049213231503/100000000000000) (1049213231569/100000000000000) (99988991514519/100000000000000) (24997247879099/25000000000000) (49988991514519/50000000000000) (12497247879099/12500000000000) (104915547867/5000000000000) (2098310957493/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/524288) = (5501/262144) by norm_num] at h5
  have h6 := trig_dbl (5501/262144) (49988991514519/50000000000000) (12497247879099/12500000000000) (104915547867/5000000000000) (2098310957493/100000000000000) (49977985452773/50000000000000) (99955970913053/100000000000000) (24977985452773/25000000000000) (49955970913053/50000000000000) (4195697945651/100000000000000) (1048924486529/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/262144) = (5501/131072) by norm_num] at h6
  have h7 := trig_dbl (5501/131072) (24977985452773/25000000000000) (49955970913053/50000000000000) (4195697945651/100000000000000) (1048924486529/25000000000000) (9982396116463/10000000000000) (12477995149329/12500000000000) (4982396116463/5000000000000) (6227995149329/6250000000000) (1048000822507/12500000000000) (4192003291123/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/131072) = (5501/65536) by norm_num] at h7
  have h8 := trig_dbl (5501/65536) (4982396116463/5000000000000) (6227995149329/6250000000000) (1048000822507/12500000000000) (4192003291123/50000000000000) (49648542122691/50000000000000) (12412135545621/12500000000000) (24648542122691/25000000000000) (6162135545621/6250000000000) (4177244182487/25000000000000) (26734362791/160000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/65536) = (5501/32768) by norm_num] at h8
  have h9 := trig_dbl (5501/32768) (24648542122691/25000000000000) (6162135545621/6250000000000) (4177244182487/25000000000000) (26734362791/160000000000) (97208100603851/100000000000000) (97208101075471/100000000000000) (47208100603851/50000000000000) (47208101075471/50000000000000) (16474076670207/50000000000000) (3294815344879/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/32768) = (5501/16384) by norm_num] at h9
  have h10 := trig_dbl (5501/16384) (47208100603851/50000000000000) (47208101075471/50000000000000) (16474076670207/50000000000000) (3294815344879/10000000000000) (22286047626233/25000000000000) (22286048071519/25000000000000) (9786047626233/12500000000000) (9786048071519/12500000000000) (31108394752107/50000000000000) (2488671613217/4000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/16384) = (5501/8192) by norm_num] at h10
  have h11 := trig_dbl (5501/8192) (9786047626233/12500000000000) (9786048071519/12500000000000) (31108394752107/50000000000000) (2488671613217/4000000000000) (957667281429/1562500000000) (15322677897293/25000000000000) (176417281429/781250000000) (2822677897293/12500000000000) (12177129304791/12500000000000) (48708520082333/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/8192) = (5501/4096) by norm_num] at h11
  have h12 := trig_dbl (5501/4096) (176417281429/781250000000) (2822677897293/12500000000000) (12177129304791/12500000000000) (48708520082333/50000000000000) (1019840337897/20000000000000) (1019841345519/20000000000000) (-8980159662103/10000000000000) (-8980158654481/10000000000000) (43996283854041/100000000000000) (21998154087401/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5501/4096) = (5501/2048) by norm_num] at h12
  exact h12

theorem rcx3_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ τ) (h4 : τ ≤ (1/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (355/2048) _ _ _ _ (355/2048) cs_0.1 cs_0.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (1/2) (148650889/250000000) (707106783/1000000000) _ _ _ _ (15428/15625) (157657/1000000) (53998/15625) (7563097/2000000) (-472971/800000) (-116207/2000000) (2805042772367/1000000000000) (-102224683211/500000000000) (-7714/15625) (139732521721/500000000000) (9461975146189/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b1 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1/2) ≤ τ) (h4 : τ ≤ (1)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1/2) (1) (2129/4096) (6934871607/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2129/4096) _ _ _ _ (6934871607/40000000000) cs_1.1 cs_1.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (1) (148650889/250000000) (707106783/1000000000) _ _ _ _ (896983/1000000) (441837/1000000) (3360359/1000000) (15222093/4000000) (-4833589/4000000) (-1298893/2000000) (2333967451897/1000000000000) (-80969503139/100000000000) (-227573/1000000) (225595900773/1000000000000) (2231597911837/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b2 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ τ) (h4 : τ ≤ (1)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (0) (1) (355/1024) (355/1024) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (355/1024) _ _ _ _ (355/1024) cs_2.1 cs_2.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (1) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (119899/125000) (141199/500000) (359697/100000) (2059583/500000) (-141199/125000) (-199601/2000000) (533993905213/250000000000) (-775415883799/1000000000000) (-119899/500000) (50170966791/500000000000) (6010407670383/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b3 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1) ≤ τ) (h4 : τ ≤ (3/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1) (3/2) (3549/4096) (6932315913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3549/4096) _ _ _ _ (6932315913/40000000000) cs_3.1 cs_3.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (3/4) (3/2) (148650889/250000000) (707106783/1000000000) _ _ _ _ (747763/1000000) (132763/200000) (6561971/2000000) (3039867/800000) (-6966173/4000000) (-300427/250000) (388980537181/250000000000) (-81447291293/50000000000) (579867/2000000) (33014466411/125000000000) (262641908085429/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (7/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (7/4) (2307/2048) (867440733/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2307/2048) _ _ _ _ (867440733/10000000000) cs_4.1 cs_4.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (7/4) (10131559/15625000) (707106783/1000000000) _ _ _ _ (11977/20000) (160147/200000) (1318831/400000) (1428847/400000) (-3207023/1600000) (-350917/200000) (226252224291/200000000000) (-1983628563477/1000000000000) (360671/400000) (150080025017/250000000000) (42861474316621/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b5 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/4) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/4) (2) (5323/4096) (3469352589/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5323/4096) _ _ _ _ (3469352589/40000000000) cs_5.1 cs_5.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (2) (10131559/15625000) (707106783/1000000000) _ _ _ _ (61323/125000) (435639/500000) (6483561/2000000) (3520923/1000000) (-9199443/4000000) (-413661/200000) (73421611013/125000000000) (-2415254829233/1000000000000) (2558889/2000000) (158297660113/250000000000) (101770116910799/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b6 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (2) (621/512) (867018683/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (621/512) _ _ _ _ (867018683/5000000000) cs_6.1 cs_6.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (2) (148650889/250000000) (648419779/1000000000) _ _ _ _ (283439/500000) (2574/3125) (13161811/4000000) (1509261/400000) (-2238483/1000000) (-463021/250000) (72764100211/125000000000) (-621199343837/250000000000) (4091763/4000000) (20303579731/50000000000) (197216065384521/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b7 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1) ≤ τ) (h4 : τ ≤ (3/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (1) (3/2) (3549/4096) (6932315913/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3549/4096) _ _ _ _ (6932315913/40000000000) cs_3.1 cs_3.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (3/2) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (775853/1000000) (315377/500000) (14160811/4000000) (4049543/1000000) (-1747163/1000000) (-300387/250000) (335769839257/200000000000) (-817101118777/500000000000) (1747163/4000000) (22397624483/50000000000) (265717471457187/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b8 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/2) ≤ τ) (h4 : τ ≤ (2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3/2) (2) (621/512) (867018683/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (621/512) _ _ _ _ (867018683/5000000000) cs_6.1 cs_6.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (1) (2) (499999999/1000000000) (594603559/1000000000) _ _ _ _ (149457/250000) (801499/1000000) (6888207/2000000) (399431/100000) (-1154627/500000) (-7239861/4000000) (609295100101/1000000000000) (-2563355753969/1000000000000) (2105583/2000000) (235922895177/500000000000) (919238820176213/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b9 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (2) ≤ τ) (h4 : τ ≤ (9/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (6033/4096) _ _ _ _ (3467230647/40000000000) cs_7.1 cs_7.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (9/4) (10131559/15625000) (707106783/1000000000) _ _ _ _ (185023/500000) (185781/200000) (3152971/1000000) (3431453/1000000) (-21017509/8000000) (-604641/250000) (17434015609/500000000000) (-1421168238651/500000000000) (1672787/1000000) (680197009357/1000000000000) (1466214025984621/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b10 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (5/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (6743/4096) _ _ _ _ (866590787/10000000000) cs_8.1 cs_8.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (5/8) (5/2) (10131559/15625000) (707106783/1000000000) _ _ _ _ (238799/1000000) (194193/200000) (12081871/4000000) (26344471/8000000) (-23859603/8000000) (-140069/50000) (-533579500203/1000000000000) (-3232423147839/1000000000000) (8261087/4000000) (366894370693/500000000000) (1260696763306141/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b11 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (2) ≤ τ) (h4 : τ ≤ (9/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (2) (9/4) (6033/4096) (3467230647/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (6033/4096) _ _ _ _ (3467230647/40000000000) cs_7.1 cs_7.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (9/4) (148650889/250000000) (648419779/1000000000) _ _ _ _ (398223/1000000) (917179/1000000) (26223331/8000000) (3556989/1000000) (-10571901/4000000) (-19430177/8000000) (36249775369/1000000000000) (-22339186823/7812500000) (2696039/1600000) (384862996683/500000000000) (175749950787547/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b12 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9/4) ≤ τ) (h4 : τ ≤ (5/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (9/4) (5/2) (6743/4096) (866590787/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (6743/4096) _ _ _ _ (866590787/10000000000) cs_8.1 cs_8.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (5/2) (148650889/250000000) (648419779/1000000000) _ _ _ _ (13733/50000) (961437/1000000) (12635503/4000000) (1373427/400000) (-2389923/800000) (-22388473/8000000) (-111269266667/200000000000) (-3237791687797/1000000000000) (8240943/4000000) (830138681421/1000000000000) (2397127742825667/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b13 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (5/2) ≤ τ) (h4 : τ ≤ (21/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (5/2) (21/8) (7275/4096) (1735532109/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7275/4096) _ _ _ _ (1735532109/40000000000) cs_9.1 cs_9.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (9/16) (21/8) (169281943/250000000) (707106783/1000000000) _ _ _ _ (125507/1000000) (991991/1000000) (729813/250000) (48817521/16000000) (-51523207/16000000) (-25140101/8000000) (-75446097051/100000000000) (-658455478031/200000000000) (302153/125000) (986485928073/1000000000000) (3047534061425049/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b14 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/8) ≤ τ) (h4 : τ ≤ (11/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (21/8) (11/4) (3815/2048) (867235569/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (3815/2048) _ _ _ _ (867235569/20000000000) cs_10.1 cs_10.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (9/16) (11/4) (169281943/250000000) (707106783/1000000000) _ _ _ _ (55879/1000000) (998337/1000000) (22529689/8000000) (47111931/16000000) (-54558291/16000000) (-13362049/4000000) (-975296017271/1000000000000) (-341341505093/100000000000) (20741561/8000000) (1041051442523/1000000000000) (3907557064453791/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b15 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (5/2) ≤ τ) (h4 : τ ≤ (11/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (5/2) (11/4) (7453/4096) (693697019/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7453/4096) _ _ _ _ (693697019/8000000000) cs_11.1 cs_11.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (11/4) (10131559/15625000) (27085111/40000000) _ _ _ _ (113489/1000000) (496719/500000) (46206393/16000000) (25146817/8000000) (-13269961/4000000) (-1032649/320000) (-523270094351/500000000000) (-3503020113247/1000000000000) (38943097/16000000) (27925835633/31250000000) (379095684062059/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b16 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (11/4) ≤ τ) (h4 : τ ≤ (23/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (11/4) (23/8) (7985/4096) (1733410167/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/4096) _ _ _ _ (1733410167/40000000000) cs_12.1 cs_12.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (9/16) (23/8) (169281943/250000000) (707106783/1000000000) _ _ _ _ (-2473/200000) (999823/1000000) (43287407/16000000) (22649709/8000000) (-57558701/16000000) (-14133537/4000000) (-146167504631/125000000000) (-3498467103603/1000000000000) (44078767/16000000) (552301946027/500000000000) (4965413752234819/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b17 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (23/8) ≤ τ) (h4 : τ ≤ (3)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (23/8) (3) (2085/1024) (21667334569/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2085/1024) _ _ _ _ (21667334569/500000000000) cs_13.1 cs_13.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (9/16) (3) (169281943/250000000) (707106783/1000000000) _ _ _ _ (-3899/50000) (498427/500000) (5176303/2000000) (42463/15625) (-30281859/8000000) (-7426363/2000000) (-1337233324693/1000000000000) (-3546782960549/1000000000000) (5800143/2000000) (1173310978211/1000000000000) (1564189327791989/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b18 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/4) ≤ τ) (h4 : τ ≤ (23/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (11/4) (23/8) (7985/4096) (1733410167/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7985/4096) _ _ _ _ (1733410167/40000000000) cs_12.1 cs_12.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (23/8) (10131559/15625000) (27085111/40000000) _ _ _ _ (711/50000) (499899/500000) (11200413/4000000) (11703867/4000000) (-14340651/4000000) (-28167183/8000000) (-120847471121/100000000000) (-348654816013/100000000000) (10972893/4000000) (1153658054777/1000000000000) (4810391832087217/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b19 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (23/8) ≤ τ) (h4 : τ ≤ (3)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (23/8) (3) (2085/1024) (21667334569/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2085/1024) _ _ _ _ (21667334569/500000000000) cs_13.1 cs_13.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (3) (10131559/15625000) (27085111/40000000) _ _ _ _ (-49187/1000000) (998689/1000000) (42077/15625) (45133413/16000000) (-30142469/8000000) (-473503/128000) (-1388016845197/1000000000000) (-3530456813701/1000000000000) (722419/250000) (1224458437477/1000000000000) (6053548654005863/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b20 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (5/2) ≤ τ) (h4 : τ ≤ (11/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (5/2) (11/4) (7453/4096) (693697019/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7453/4096) _ _ _ _ (693697019/8000000000) cs_11.1 cs_11.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (11/4) (148650889/250000000) (648419779/1000000000) _ _ _ _ (147121/1000000) (989017/1000000) (24046849/8000000) (6543001/2000000) (-2672809/800000) (-25444831/8000000) (-1089205604227/1000000000000) (-3527856519649/1000000000000) (19338977/8000000) (920474924003/1000000000000) (245739128720459/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b21 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (11/4) ≤ τ) (h4 : τ ≤ (3)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (11/4) (3) (8163/4096) (1735303521/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8163/4096) _ _ _ _ (1735303521/20000000000) cs_14.1 cs_14.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (3/4) (3) (148650889/250000000) (648419779/1000000000) _ _ _ _ (22427/1000000) (31239/31250) (22642639/8000000) (12332181/4000000) (-14748023/4000000) (-3556443/1000000) (-30612414251/20000000000) (-3683267747953/1000000000000) (876999/320000) (525113836677/500000000000) (623389825442099/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b22 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (2) ≤ τ) (h4 : τ ≤ (5/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/1024) _ _ _ _ (346595279/2000000000) cs_15.1 cs_15.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (5/2) (109050773/200000000) (594603559/1000000000) _ _ _ _ (184467/500000) (929347/1000000) (6484393/2000000) (15011947/4000000) (-22906813/8000000) (-2050173/800000) (-76031747237/125000000000) (-3359383347737/1000000000000) (3532921/2000000) (293437431339/500000000000) (573992519527393/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b23 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (2) ≤ τ) (h4 : τ ≤ (5/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (2) (5/2) (1597/1024) (346595279/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1597/1024) _ _ _ _ (346595279/2000000000) cs_15.1 cs_15.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (5/2) (499999999/1000000000) (136313467/250000000) _ _ _ _ (400053/1000000) (458191/500000) (5412751/1600000) (3891167/1000000) (-1432711/500000) (-10203391/4000000) (-157662281009/250000000000) (-336181238343/100000000000) (14262059/8000000) (347152417553/500000000000) (553711791623807/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b24 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (5/2) ≤ τ) (h4 : τ ≤ (11/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (5/2) (11/4) (7453/4096) (693697019/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (7453/4096) _ _ _ _ (693697019/8000000000) cs_11.1 cs_11.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (11/4) (109050773/200000000) (594603559/1000000000) _ _ _ _ (23819/125000) (39263/40000) (1267403/400000) (13750881/4000000) (-5323557/1600000) (-12627553/4000000) (-1144546412897/1000000000000) (-878324324249/250000000000) (4812599/2000000) (204302855283/200000000000) (149386639563703/40000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b25 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (11/4) ≤ τ) (h4 : τ ≤ (3)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (11/4) (3) (8163/4096) (1735303521/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8163/4096) _ _ _ _ (1735303521/20000000000) cs_14.1 cs_14.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (3) (109050773/200000000) (594603559/1000000000) _ _ _ _ (14753/200000) (39887/40000) (60377/20000) (5243783/1600000) (-5857919/1600000) (-2814489/800000) (-1627093145957/1000000000000) (-731497507253/200000000000) (272379/100000) (36021086227/31250000000) (1470073456537279/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b26 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (5/2) ≤ τ) (h4 : τ ≤ (3)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (5/2) (3) (61/32) (693528197/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (61/32) _ _ _ _ (693528197/4000000000) cs_16.1 cs_16.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (3) (499999999/1000000000) (136313467/250000000) _ _ _ _ (88379/500000) (123019/125000) (12581269/4000000) (114359/31250) (-3494713/1000000) (-656663/200000) (-919592394887/500000000000) (-3905841984769/1000000000000) (9753141/4000000) (218009053677/250000000000) (111503032802389/20000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b27 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3) ≤ τ) (h4 : τ ≤ (25/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 36 (169281943/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (25/8) (8695/4096) (1734447739/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8695/4096) _ _ _ _ (1734447739/40000000000) cs_17.1 cs_17.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (9/16) (25/8) (169281943/250000000) (707106783/1000000000) _ _ _ _ (-139859/1000000) (99007/100000) (39551397/16000000) (10417849/4000000) (-3171347/800000) (-1942411/500000) (-369676070043/250000000000) (-886822929617/250000000000) (48502373/16000000) (250888076303/200000000000) (488872852344743/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b28 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (25/8) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (25/8) (13/4) (4525/2048) (43387717813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (43387717813/1000000000000) cs_18.1 cs_18.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (13/4) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-41061/200000) (195719/200000) (14932007/6400000) (1969493/800000) (-26386591/6400000) (-6506657/1600000) (-1574415276321/1000000000000) (-1744552174661/500000000000) (4037563/1280000) (1364121557177/1000000000000) (9436362085255567/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b29 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (25/8) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (25/8) (13/4) (4525/2048) (43387717813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (43387717813/1000000000000) cs_18.1 cs_18.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (13/4) (169281943/250000000) (345977471/500000000) _ _ _ _ (-47253/250000) (981873/1000000) (19159983/8000000) (20189109/8000000) (-13159077/3200000) (-129852849/32000000) (-1613920010119/1000000000000) (-3480054910751/1000000000000) (25208367/8000000) (1388645314539/1000000000000) (2317250064253549/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b30 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3) ≤ τ) (h4 : τ ≤ (25/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (25/8) (8695/4096) (1734447739/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (8695/4096) _ _ _ _ (1734447739/40000000000) cs_17.1 cs_17.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (25/8) (10131559/15625000) (27085111/40000000) _ _ _ _ (-27299/250000) (993919/1000000) (5171843/2000000) (21735889/8000000) (-31553551/8000000) (-61894791/16000000) (-771295305241/500000000000) (-882351017963/250000000000) (6045411/2000000) (1305511262969/1000000000000) (1889735704149873/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b31 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (25/8) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (25/8) (13/4) (4525/2048) (43387717813/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4525/2048) _ _ _ _ (43387717813/1000000000000) cs_18.1 cs_18.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (13/4) (10131559/15625000) (27085111/40000000) _ _ _ _ (-33001/200000) (986191/1000000) (1986963/800000) (41876647/16000000) (-32889669/8000000) (-64463137/16000000) (-334762463019/200000000000) (-869801537877/250000000000) (2514979/800000) (1399097785587/1000000000000) (9369972228391967/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b32 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (53/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (53/16) (2329/1024) (867429061/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2329/1024) _ _ _ _ (867429061/40000000000) cs_19.1 cs_19.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (53/16) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-122533/500000) (969403/1000000) (36562727/16000000) (37654663/16000000) (-27103907/6400000) (-6703/1600) (-1573650191421/1000000000000) (-3321043388763/1000000000000) (52246951/16000000) (95931182617/62500000000) (2621938299755027/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b33 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (53/16) ≤ τ) (h4 : τ ≤ (27/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (53/16) (27/8) (9493/4096) (869791283/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (9493/4096) _ _ _ _ (869791283/40000000000) cs_20.1 cs_20.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (27/8) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-269833/1000000) (962803/1000000) (71565989/32000000) (18440357/8000000) (-137938703/32000000) (-68218117/16000000) (-807988718623/500000000000) (-1628518084407/500000000000) (106104613/32000000) (1592898669001/1000000000000) (11636435815950837/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b34 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (27/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (27/8) (9405/4096) (868284843/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (9405/4096) _ _ _ _ (868284843/20000000000) cs_21.1 cs_21.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (27/8) (169281943/250000000) (345977471/500000000) _ _ _ _ (-120411/500000) (485233/500000) (18368689/8000000) (38798721/16000000) (-1366419/320000) (-67354073/16000000) (-1713955070437/1000000000000) (-3380538083753/1000000000000) (26074993/8000000) (748397133743/500000000000) (11424665318134233/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b35 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (55/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (55/16) (9671/4096) (21712250863/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (9671/4096) _ _ _ _ (21712250863/1000000000000) cs_22.1 cs_22.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (55/16) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-14659/50000) (59747/62500) (17528369/8000000) (451991/200000) (-17534047/4000000) (-8670629/2000000) (-827446422513/500000000000) (-794898633331/250000000000) (26910129/8000000) (82725835811/50000000000) (12889592042660927/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b36 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (55/16) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (55/16) (7/2) (1231/512) (108591289/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1231/512) _ _ _ _ (108591289/5000000000) cs_23.1 cs_23.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (7/2) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-157551/500000) (118619/125000) (34389097/16000000) (88739/40000) (-142523/32000) (-35235961/8000000) (-338098977459/200000000000) (-3090997701849/1000000000000) (87289/25600) (214901705147/125000000000) (7127400359098771/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b37 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (7/2) (305/128) (5430095811/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (305/128) _ _ _ _ (5430095811/125000000000) cs_24.1 cs_24.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (7/2) (169281943/250000000) (345977471/500000000) _ _ _ _ (-143613/500000) (478879/500000) (706941/320000) (37406179/16000000) (-35338431/8000000) (-69623531/16000000) (-112381709609/62500000000) (-403894826751/125000000000) (26864757/8000000) (161808190449/100000000000) (13989325358354481/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b38 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (27/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (27/8) (9405/4096) (868284843/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (9405/4096) _ _ _ _ (868284843/20000000000) cs_21.1 cs_21.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (27/8) (10131559/15625000) (27085111/40000000) _ _ _ _ (-108023/500000) (24407/25000) (9558973/4000000) (20202249/8000000) (-17072681/4000000) (-4180147/1000000) (-446222790537/250000000000) (-3379042493541/1000000000000) (13015709/4000000) (1505605796737/1000000000000) (2883830656565107/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b39 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (7/2) (305/128) (5430095811/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (305/128) _ _ _ _ (5430095811/125000000000) cs_24.1 cs_24.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (7/2) (10131559/15625000) (27085111/40000000) _ _ _ _ (-261991/1000000) (482483/500000) (18456343/8000000) (39104609/16000000) (-17659881/4000000) (-4321911/1000000) (-14685551059/7812500000) (-3229451619711/1000000000000) (5368011/1600000) (162521553129/100000000000) (14109389553653079/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b40 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (13/4) (1109/512) (433563563/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1109/512) _ _ _ _ (433563563/5000000000) cs_25.1 cs_25.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (13/4) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-107109/1000000) (497073/500000) (41399577/16000000) (4548327/1600000) (-32112141/8000000) (-628017/160000) (-1840375834243/1000000000000) (-1835887917737/500000000000) (48254553/16000000) (1228815478753/1000000000000) (9055230049371073/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b41 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (13/4) (1109/512) (433563563/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1109/512) _ _ _ _ (433563563/5000000000) cs_25.1 cs_25.2 hx.1 hx.2
  exact boxE2_pt σ τ (11/16) (3/4) (13/4) (148650889/250000000) (155232227/250000000) _ _ _ _ (-19353/250000) (498449/500000) (2700399/1000000) (11817847/4000000) (-7979913/2000000) (-31266379/8000000) (-1912727913501/1000000000000) (-1824883100917/500000000000) (3010047/1000000) (320772575401/250000000000) (1752170607411049/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b42 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (27/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (27/8) (9405/4096) (868284843/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (9405/4096) _ _ _ _ (868284843/20000000000) cs_21.1 cs_21.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (27/8) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-183799/1000000) (491431/500000) (40264683/16000000) (21207103/8000000) (-16978501/4000000) (-8320443/2000000) (-1873671130351/1000000000000) (-3360402291569/1000000000000) (52027819/16000000) (97175020109/62500000000) (11135644232674613/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b43 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (27/8) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (27/8) (7/2) (305/128) (5430095811/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (305/128) _ _ _ _ (5430095811/125000000000) cs_24.1 cs_24.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (7/2) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-28637/125000) (973301/1000000) (3904159/1600000) (5152161/2000000) (-14050827/3200000) (-34411321/8000000) (-24766332273/12500000000) (-401479082141/125000000000) (26851867/8000000) (104551017261/62500000000) (13606834583696503/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b44 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (7/2) (4791/2048) (1733193281/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4791/2048) _ _ _ _ (1733193281/20000000000) cs_26.1 cs_26.2 hx.1 hx.2
  exact boxE2_pt σ τ (11/16) (3/4) (7/2) (148650889/250000000) (155232227/250000000) _ _ _ _ (-87651/500000) (984413/1000000) (10167839/4000000) (4478431/1600000) (-17220423/4000000) (-67196071/16000000) (-2188160980137/1000000000000) (-867018913483/250000000000) (12972671/4000000) (371776832927/250000000000) (13134417132049121/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b45 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (57/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (57/16) (5013/2048) (27173469/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5013/2048) _ _ _ _ (27173469/1250000000) cs_27.1 cs_27.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (57/16) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-335607/1000000) (117737/125000) (67568761/32000000) (27261/12500) (-72346723/16000000) (-8942521/2000000) (-862031725531/500000000000) (-597974562237/200000000000) (110526457/32000000) (1787323628417/1000000000000) (7870025998338987/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b46 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (57/16) ≤ τ) (h4 : τ ≤ (29/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (57/16) (29/8) (10203/4096) (867669341/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10203/4096) _ _ _ _ (867669341/40000000000) cs_28.1 cs_28.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (29/8) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-177357/500000) (233717/250000) (6649227/3200000) (858959/400000) (-36696727/8000000) (-36285653/8000000) (-1755275662843/1000000000000) (-575566458559/200000000000) (55947831/16000000) (929344203299/500000000000) (3470752439499419/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b47 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (57/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (57/16) (5013/2048) (27173469/1250000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5013/2048) _ _ _ _ (27173469/1250000000) cs_27.1 cs_27.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (57/16) (169281943/250000000) (345977471/500000000) _ _ _ _ (-79607/250000) (947841/1000000) (349287/160000) (7207151/3200000) (-72177333/16000000) (-142769969/32000000) (-1780471877377/1000000000000) (-745718107787/250000000000) (13827023/4000000) (904372966317/500000000000) (7721890682705881/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b48 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57/16) ≤ τ) (h4 : τ ≤ (29/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (57/16) (29/8) (10203/4096) (867669341/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10203/4096) _ _ _ _ (867669341/40000000000) cs_28.1 cs_28.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (29/8) (169281943/250000000) (345977471/500000000) _ _ _ _ (-84383/250000) (117651/125000) (8602383/4000000) (17759753/8000000) (-4576607/1000000) (-9052197/2000000) (-1814595470739/1000000000000) (-2871254957649/1000000000000) (2800579/800000) (939762534651/500000000000) (17023803397097383/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b49 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (29/8) ≤ τ) (h4 : τ ≤ (59/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 34 (691954939/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (29/8) (59/16) (10381/4096) (10882649769/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10381/4096) _ _ _ _ (10882649769/500000000000) cs_29.1 cs_29.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (17/32) (59/16) (691954939/1000000000) (707106783/1000000000) _ _ _ _ (-372451/1000000) (115993/125000) (65554541/32000000) (423643/200000) (-14880689/3200000) (-36783511/8000000) (-1785723010507/1000000000000) (-22034950381/8000000000) (113228269/32000000) (1933218549763/1000000000000) (2388098615388263/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b50 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (59/16) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (59/16) (15/4) (5279/2048) (86660837/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5279/2048) _ _ _ _ (86660837/4000000000) cs_30.1 cs_30.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (15/4) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-7863/20000) (183873/200000) (12851139/6400000) (66291/32000) (-481941/102400) (-7468029/1600000) (-224460403283/125000000000) (-2617725402359/1000000000000) (22915779/6400000) (252526860003/125000000000) (20732923491525693/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b51 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (59/16) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (59/16) (15/4) (5279/2048) (86660837/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5279/2048) _ _ _ _ (86660837/4000000000) cs_30.1 cs_30.2 hx.1 hx.2
  exact boxE2_pt σ τ (33/64) (17/32) (15/4) (691954939/1000000000) (349744919/500000000) _ _ _ _ (-96143/250000) (461493/500000) (2045491/1000000) (6749397/3200000) (-75223029/16000000) (-149215421/32000000) (-1828269143669/1000000000000) (-1307467819377/500000000000) (3583779/1000000) (2029790703271/1000000000000) (4106064155286889/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b52 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (29/8) ≤ τ) (h4 : τ ≤ (59/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (29/8) (59/16) (10381/4096) (10882649769/500000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10381/4096) _ _ _ _ (10882649769/500000000000) cs_29.1 cs_29.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (59/16) (169281943/250000000) (345977471/500000000) _ _ _ _ (-71061/200000) (934643/1000000) (33956909/16000000) (70138409/32000000) (-37118823/8000000) (-146830039/32000000) (-923889416263/500000000000) (-2748231022791/1000000000000) (56696429/16000000) (976705473033/500000000000) (146390915489347/7812500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b53 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (59/16) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (59/16) (15/4) (5279/2048) (86660837/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5279/2048) _ _ _ _ (86660837/4000000000) cs_30.1 cs_30.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (15/4) (169281943/250000000) (345977471/500000000) _ _ _ _ (-371781/1000000) (928213/1000000) (671461/320000) (69374307/32000000) (-75215001/16000000) (-148758227/32000000) (-1879203502943/1000000000000) (-2614656565927/1000000000000) (28683517/8000000) (126916580209/62500000000) (2574446719556569/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b54 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (29/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 40 (10131559/15625000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (29/8) (5057/2048) (868404983/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (868404983/20000000000) cs_31.1 cs_31.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (5/8) (29/8) (10131559/15625000) (27085111/40000000) _ _ _ _ (-18921/62500) (952969/1000000) (4475947/2000000) (30413/12800) (-7283089/1600000) (-71272449/16000000) (-1962060897591/1000000000000) (-3032723792123/1000000000000) (1379567/400000) (109866486139/62500000000) (857635844348619/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b55 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (29/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 38 (8282729/12500000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (29/8) (15/4) (10469/4096) (347149799/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10469/4096) _ _ _ _ (347149799/8000000000) cs_32.1 cs_32.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (19/32) (15/4) (8282729/12500000) (27085111/40000000) _ _ _ _ (-173379/500000) (117231/125000) (34456599/16000000) (18252837/8000000) (-3736587/800000) (-735693/160000) (-250043257789/125000000000) (-2784521691093/1000000000000) (56649111/16000000) (1920586009733/1000000000000) (2020045786372573/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b56 (σ τ : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (29/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 38 40 (10131559/15625000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (29/8) (15/4) (10469/4096) (347149799/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10469/4096) _ _ _ _ (347149799/8000000000) cs_32.1 cs_32.2 hx.1 hx.2
  exact boxE2_pt σ τ (19/32) (5/8) (15/4) (10131559/15625000) (662618323/1000000000) _ _ _ _ (-329987/1000000) (943879/1000000) (4450717/2000000) (3012679/1280000) (-37272101/8000000) (-146824577/32000000) (-515878758897/250000000000) (-694383495601/250000000000) (7090613/2000000) (485355652267/250000000000) (1981673858953817/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b57 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (61/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (61/16) (10735/4096) (870960697/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10735/4096) _ _ _ _ (870960697/40000000000) cs_33.1 cs_33.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (61/16) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-204119/500000) (456383/500000) (12721029/6400000) (16408699/8000000) (-152491211/32000000) (-9451147/2000000) (-28498059177/15625000000) (-2474641265029/1000000000000) (115859609/32000000) (262607187371/125000000000) (5690830541642627/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b58 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (61/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (61/16) (10735/4096) (870960697/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10735/4096) _ _ _ _ (870960697/40000000000) cs_33.1 cs_33.2 hx.1 hx.2
  exact boxE2_pt σ τ (33/64) (17/32) (61/16) (691954939/1000000000) (349744919/500000000) _ _ _ _ (-399713/1000000) (916531/1000000) (64816151/32000000) (133698139/64000000) (-152332989/32000000) (-60430119/12800000) (-1857618316761/1000000000000) (-1236036811999/500000000000) (23195883/6400000) (1055034480817/500000000000) (22538996117876559/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b59 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (61/16) ≤ τ) (h4 : τ ≤ (123/32)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (61/16) (123/32) (10869/4096) (1367603529/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10869/4096) _ _ _ _ (1367603529/125000000000) cs_34.1 cs_34.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (123/32) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-41873/100000) (227/250) (509351/256000) (202457/100000) (-15365379/3200000) (-7639053/1600000) (-905185283963/500000000000) (-1151985850047/500000000000) (23453263/6400000) (2209932681099/1000000000000) (2979965202523881/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b60 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (123/32) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (123/32) (31/8) (10957/4096) (435859899/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10957/4096) _ _ _ _ (435859899/40000000000) cs_35.1 cs_35.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (31/8) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-6646/15625) (904921/1000000) (63454083/32000000) (16142919/8000000) (-309092537/64000000) (-9604279/2000000) (-912099921289/500000000000) (-139061082423/62500000000) (23579623/6400000) (2252715775571/1000000000000) (623966715056903/25000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b61 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (61/16) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (61/16) (31/8) (10913/4096) (5420753933/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10913/4096) _ _ _ _ (5420753933/250000000000) cs_36.1 cs_36.2 hx.1 hx.2
  exact boxE2_pt σ τ (33/64) (17/32) (31/8) (691954939/1000000000) (349744919/500000000) _ _ _ _ (-25851/62500) (910341/1000000) (32161497/16000000) (16587621/8000000) (-154156917/32000000) (-305749029/64000000) (-37733852227/20000000000) (-1158713911217/500000000000) (58632921/16000000) (2194187801919/1000000000000) (12355362971703593/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b62 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (61/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (61/16) (10735/4096) (870960697/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10735/4096) _ _ _ _ (870960697/40000000000) cs_33.1 cs_33.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (61/16) (169281943/250000000) (345977471/500000000) _ _ _ _ (-77399/200000) (921973/1000000) (6651933/3200000) (68750271/32000000) (-19039789/4000000) (-150622349/32000000) (-477612342427/250000000000) (-494367088861/200000000000) (11605469/3200000) (1055268622673/500000000000) (4521192942785591/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b63 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (61/16) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (61/16) (31/8) (10913/4096) (5420753933/250000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10913/4096) _ _ _ _ (5420753933/250000000000) cs_36.1 cs_36.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (31/8) (169281943/250000000) (345977471/500000000) _ _ _ _ (-12531/31250) (228993/250000) (8254437/4000000) (4266777/2000000) (-19267977/4000000) (-7621293/1600000) (-97061497127/50000000000) (-289653859527/125000000000) (14670309/4000000) (1097122872787/500000000000) (12389618863972659/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b64 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (125/32)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (125/32) (5523/2048) (1354002511/125000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5523/2048) _ _ _ _ (1354002511/125000000000) cs_37.1 cs_37.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (125/32) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-215831/500000) (225481/250000) (63276601/32000000) (16098589/8000000) (-777121/160000) (-19317697/4000000) (-367660473529/200000000000) (-535634637743/250000000000) (118529337/32000000) (45932039469/20000000000) (2612151325545947/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b65 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (125/32) ≤ τ) (h4 : τ ≤ (63/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (125/32) (63/16) (11135/4096) (10899686329/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11135/4096) _ _ _ _ (10899686329/1000000000000) cs_38.1 cs_38.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (63/16) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-43769/100000) (179803/200000) (252547/128000) (6425461/3200000) (-62515251/12800000) (-15540093/3200000) (-115799568639/62500000000) (-257311760373/125000000000) (11916107/3200000) (2340934589453/1000000000000) (6832409494784347/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b66 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (63/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (63/16) (5545/2048) (434949863/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5545/2048) _ _ _ _ (434949863/20000000000) cs_39.1 cs_39.2 hx.1 hx.2
  exact boxE2_pt σ τ (33/64) (17/32) (63/16) (691954939/1000000000) (349744919/500000000) _ _ _ _ (-426331/1000000) (904457/1000000) (12795453/6400000) (131998689/64000000) (-155921347/32000000) (-309232913/64000000) (-7484607807/3906250000) (-86208366991/40000000000) (118547633/32000000) (2280707963881/1000000000000) (13528028212997593/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b67 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (63/16) ≤ τ) (h4 : τ ≤ (127/32)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (63/16) (127/32) (11223/4096) (437505577/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11223/4096) _ _ _ _ (437505577/40000000000) cs_40.1 cs_40.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (127/32) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-443433/1000000) (224049/250000) (126068967/64000000) (16038099/8000000) (-157138041/32000000) (-15624651/3200000) (-933591281849/500000000000) (-394643805687/200000000000) (47917563/12800000) (1192886300877/500000000000) (14292228972691213/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b68 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (127/32) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 32 33 (139897967/200000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (127/32) (4) (707/256) (27174933/2500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (707/256) _ _ _ _ (27174933/2500000000) cs_41.1 cs_41.2 hx.1 hx.2
  exact boxE2_pt σ τ (1/2) (33/64) (4) (139897967/200000000) (707106783/1000000000) _ _ _ _ (-4489/10000) (89347/100000) (393559/200000) (200273/100000) (-6318983/1280000) (-7853947/1600000) (-1881727902579/1000000000000) (-942104662351/500000000000) (752679/200000) (1215967560559/500000000000) (29887421619000997/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b69 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/16) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (63/16) (4) (2817/1024) (21709540069/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2817/1024) _ _ _ _ (21709540069/1000000000000) cs_42.1 cs_42.2 hx.1 hx.2
  exact boxE2_pt σ τ (33/64) (17/32) (4) (691954939/1000000000) (349744919/500000000) _ _ _ _ (-218953/500000) (898909/1000000) (15944789/8000000) (65795927/32000000) (-31525737/6400000) (-312606837/64000000) (-389176434039/200000000000) (-1982514561729/1000000000000) (29957781/8000000) (2370785828193/1000000000000) (29586043428260219/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b70 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (63/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (63/16) (5545/2048) (434949863/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5545/2048) _ _ _ _ (434949863/20000000000) cs_39.1 cs_39.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (63/16) (169281943/250000000) (345977471/500000000) _ _ _ _ (-51727/125000) (910251/1000000) (656961/320000) (33965209/16000000) (-15590943/3200000) (-154171547/32000000) (-493030387011/250000000000) (-1077522226543/500000000000) (29666137/8000000) (2280360669531/1000000000000) (13562956163106079/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b71 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (63/16) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 34 36 (169281943/250000000) (345977471/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (63/16) (4) (2817/1024) (21709540069/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2817/1024) _ _ _ _ (21709540069/1000000000000) cs_42.1 cs_42.2 hx.1 hx.2
  exact boxE2_pt σ τ (17/32) (9/16) (4) (169281943/250000000) (345977471/500000000) _ _ _ _ (-212757/500000) (904841/1000000) (6550137/3200000) (33868283/16000000) (-78808833/16000000) (-155861797/32000000) (-250409451731/125000000000) (-1982375974467/1000000000000) (59983581/16000000) (2370028155687/1000000000000) (5931403185873463/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b72 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 38 (8282729/12500000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (31/8) (1353/512) (216836003/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1353/512) _ _ _ _ (216836003/5000000000) cs_43.1 cs_43.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (19/32) (31/8) (8282729/12500000) (27085111/40000000) _ _ _ _ (-377371/1000000) (462977/500000) (13543363/6400000) (35899001/16000000) (-76639357/16000000) (-37710819/8000000) (-1033691384679/500000000000) (-78125408757/31250000000) (116020303/32000000) (519819793541/250000000000) (759225333411759/31250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b73 (σ τ : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 38 40 (10131559/15625000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (31/8) (1353/512) (216836003/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1353/512) _ _ _ _ (216836003/5000000000) cs_43.1 cs_43.2 hx.1 hx.2
  exact boxE2_pt σ τ (19/32) (5/8) (31/8) (10131559/15625000) (662618323/1000000000) _ _ _ _ (-90187/250000) (233139/250000) (4378747/2000000) (18537731/8000000) (-2389207/500000) (-1505337/320000) (-2135133824609/1000000000000) (-623496749991/250000000000) (7264731/2000000) (262336920141/125000000000) (11912395074512087/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b74 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (63/16)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 38 (8282729/12500000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (63/16) (5545/2048) (434949863/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5545/2048) _ _ _ _ (434949863/20000000000) cs_39.1 cs_39.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (19/32) (63/16) (8282729/12500000) (27085111/40000000) _ _ _ _ (-198619/500000) (458803/500000) (34050387/16000000) (8791653/4000000) (-77788339/16000000) (-38466149/8000000) (-2041878596917/1000000000000) (-537611254421/250000000000) (59473619/16000000) (1148865903441/500000000000) (26591588664943433/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b75 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (63/16) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 36 38 (8282729/12500000) (27085111/40000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (63/16) (4) (2817/1024) (21709540069/1000000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2817/1024) _ _ _ _ (21709540069/1000000000000) cs_42.1 cs_42.2 hx.1 hx.2
  exact boxE2_pt σ τ (9/16) (19/32) (4) (8282729/12500000) (27085111/40000000) _ _ _ _ (-40909/100000) (14256/15625) (33957517/16000000) (17537223/8000000) (-122881/25000) (-38889279/8000000) (-1037309484231/500000000000) (-1978225701627/1000000000000) (60139277/16000000) (2386557965561/1000000000000) (14534074931238719/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b76 (σ τ : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 38 40 (10131559/15625000) (662618323/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (4) (11179/4096) (1733627053/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (1733627053/40000000000) cs_44.1 cs_44.2 hx.1 hx.2
  exact boxE2_pt σ τ (19/32) (5/8) (4) (10131559/15625000) (662618323/1000000000) _ _ _ _ (-9673/25000) (230501/250000) (4340361/2000000) (9190089/4000000) (-9779889/2000000) (-7700427/1600000) (-440905760987/200000000000) (-2171620719951/1000000000000) (7435721/2000000) (2268002070311/1000000000000) (28495458293079989/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b77 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (29/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (29/8) (5057/2048) (868404983/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5057/2048) _ _ _ _ (868404983/20000000000) cs_31.1 cs_31.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (29/8) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-134771/500000) (192577/200000) (19009291/8000000) (20106947/8000000) (-72443651/16000000) (-35470841/8000000) (-1037741872979/500000000000) (-3016598918069/1000000000000) (5526927/1600000) (180342581717/100000000000) (826323527069351/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b78 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (29/8) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (29/8) (15/4) (10469/4096) (347149799/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (10469/4096) _ _ _ _ (347149799/8000000000) cs_32.1 cs_32.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (15/4) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-7629/25000) (238049/250000) (2326433/1000000) (246453/100000) (-18622291/4000000) (-9115831/2000000) (-2160721812593/1000000000000) (-2775483253961/1000000000000) (3547073/1000000) (1946706500823/1000000000000) (9979247741727421/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b79 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (15/4) (2573/1024) (1733603629/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2573/1024) _ _ _ _ (1733603629/20000000000) cs_45.1 cs_45.2 hx.1 hx.2
  exact boxE2_pt σ τ (11/16) (3/4) (15/4) (148650889/250000000) (155232227/250000000) _ _ _ _ (-10219/40000) (120839/125000) (9701843/4000000) (8585939/3200000) (-3666561/800000) (-4458913/1000000) (-1201168723653/500000000000) (-773339246549/250000000000) (13789443/4000000) (1741142978351/1000000000000) (3845659161472737/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b80 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (31/8) (1353/512) (216836003/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1353/512) _ _ _ _ (216836003/5000000000) cs_43.1 cs_43.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (31/8) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-336099/1000000) (23543/25000) (36673359/16000000) (19446449/8000000) (-38199809/8000000) (-747857/160000) (-1119898951723/500000000000) (-498438535501/200000000000) (11636739/3200000) (1051161397067/500000000000) (5993393561991347/250000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b81 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 40 44 (124185781/200000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (4) (11179/4096) (1733627053/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (1733627053/40000000000) cs_44.1 cs_44.2 hx.1 hx.2
  exact boxE2_pt σ τ (5/8) (11/16) (4) (124185781/200000000) (648419779/1000000000) _ _ _ _ (-72519/200000) (931839/1000000) (36380913/16000000) (19303593/8000000) (-78184581/16000000) (-1195743/250000) (-1157641857637/500000000000) (-1085053573207/500000000000) (59586993/16000000) (2269978986867/1000000000000) (28649556357451369/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b82 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (31/8)) : CE2 σ τ := by
  have hr := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (31/8) (1353/512) (216836003/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1353/512) _ _ _ _ (216836003/5000000000) cs_43.1 cs_43.2 hx.1 hx.2
  exact boxE2_pt σ τ (11/16) (3/4) (31/8) (148650889/250000000) (155232227/250000000) _ _ _ _ (-75947/250000) (476317/500000) (973269/400000) (5142477/2000000) (-1187389/250000) (-37216343/8000000) (-592298840941/250000000000) (-495785041631/200000000000) (7296649/2000000) (133947212107/62500000000) (2307669594339433/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b83 (σ τ : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (31/8) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 44 48 (148650889/250000000) (155232227/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (31/8) (4) (11179/4096) (1733627053/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (11179/4096) _ _ _ _ (1733627053/40000000000) cs_44.1 cs_44.2 hx.1 hx.2
  exact boxE2_pt σ τ (11/16) (3/4) (4) (148650889/250000000) (155232227/250000000) _ _ _ _ (-330639/1000000) (943651/1000000) (19334011/8000000) (40885963/16000000) (-19444989/4000000) (-76175027/16000000) (-245194260771/100000000000) (-2158876292543/1000000000000) (29914459/8000000) (28847650033/12500000000) (27555905793873303/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b84 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (3) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (13/4) (1109/512) (433563563/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1109/512) _ _ _ _ (433563563/5000000000) cs_25.1 cs_25.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (13/4) (109050773/200000000) (594603559/1000000000) _ _ _ _ (-1721/50000) (999307/1000000) (5729087/2000000) (12474691/4000000) (-31873437/8000000) (-3080529/800000) (-252379829507/125000000000) (-3644481872763/1000000000000) (6004447/2000000) (1318448774493/1000000000000) (4497800775786567/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b85 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (7/2) (4791/2048) (1733193281/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4791/2048) _ _ _ _ (1733193281/20000000000) cs_26.1 cs_26.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (7/2) (109050773/200000000) (594603559/1000000000) _ _ _ _ (-32319/250000) (991507/1000000) (10885813/4000000) (5970979/2000000) (-6871289/1600000) (-16553193/4000000) (-2333935837979/1000000000000) (-3459576761273/1000000000000) (12954229/4000000) (758067822343/500000000000) (268256887453271/20000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b86 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3) ≤ τ) (h4 : τ ≤ (13/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (3) (13/4) (1109/512) (433563563/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (1109/512) _ _ _ _ (433563563/5000000000) cs_25.1 cs_25.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (13/4) (499999999/1000000000) (136313467/250000000) _ _ _ _ (5033/250000) (999697/1000000) (1230841/400000) (13318173/4000000) (-492299/125000) (-1218687/320000) (-1077778433497/500000000000) (-360259817649/100000000000) (5993149/2000000) (713373172499/500000000000) (1694508951409137/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b87 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (13/4) ≤ τ) (h4 : τ ≤ (7/2)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (13/4) (7/2) (4791/2048) (1733193281/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (4791/2048) _ _ _ _ (1733193281/20000000000) cs_26.1 cs_26.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (7/2) (499999999/1000000000) (136313467/250000000) _ _ _ _ (-17697/250000) (997391/1000000) (473339/160000) (643313/200000) (-2118661/500000) (-32759609/8000000) (-2514581387303/1000000000000) (-3413470915569/1000000000000) (12966083/4000000) (406343506519/250000000000) (49072304549387/3906250000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b88 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (15/4) (2573/1024) (1733603629/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2573/1024) _ _ _ _ (1733603629/20000000000) cs_45.1 cs_45.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (15/4) (109050773/200000000) (594603559/1000000000) _ _ _ _ (-3253/15625) (195597/200000) (5232407/2000000) (2309379/800000) (-7312659/1600000) (-17584463/4000000) (-103385922527/40000000000) (-3084725005983/1000000000000) (6897943/2000000) (1763456797889/1000000000000) (19545449640751729/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b89 (σ τ : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 48 56 (109050773/200000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (4) (5501/2048) (693865841/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5501/2048) _ _ _ _ (693865841/8000000000) cs_46.1 cs_46.2 hx.1 hx.2
  exact boxE2_pt σ τ (3/4) (7/8) (4) (109050773/200000000) (594603559/1000000000) _ _ _ _ (-270653/1000000) (962573/1000000) (20486947/8000000) (11341373/4000000) (-38500659/8000000) (-1849839/400000) (-2792101986773/1000000000000) (-1267384693749/500000000000) (29147843/8000000) (2059792036261/1000000000000) (13950307471075569/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b90 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (7/2) ≤ τ) (h4 : τ ≤ (15/4)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (7/2) (15/4) (2573/1024) (1733603629/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (2573/1024) _ _ _ _ (1733603629/20000000000) cs_45.1 cs_45.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (15/4) (499999999/1000000000) (136313467/250000000) _ _ _ _ (-147803/1000000) (197783/200000) (5739981/2000000) (25085557/8000000) (-3607937/800000) (-34794849/8000000) (-1403782928521/500000000000) (-3043897844521/1000000000000) (1384481/400000) (186593589163/100000000000) (364390650685111/20000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rcx3_b91 (σ τ : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (15/4) ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  have hr := rpow_encl σ 56 64 (499999999/1000000000) (136313467/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx := phase_bound τ (15/4) (4) (5501/2048) (693865841/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have hcs := trig_shift (τ * Real.log 2) (5501/2048) _ _ _ _ (693865841/8000000000) cs_46.1 cs_46.2 hx.1 hx.2
  exact boxE2_pt σ τ (7/8) (1) (4) (499999999/1000000000) (136313467/250000000) _ _ _ _ (-210123/1000000) (244393/250000) (2825403/1000000) (24768491/8000000) (-237539/50000) (-18304211/4000000) (-3048843950837/1000000000000) (-2502218304521/1000000000000) (733179/200000) (1076262958439/500000000000) (5180483526414153/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hr (by norm_num) hcs.1 hcs.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 8000000 in
theorem rcx3 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ 1) (h3 : 0 ≤ τ) (h4 : τ ≤ (4)) : CE2 σ τ := by
  rcases le_total τ (2) with hh | hh
  · 
    rcases le_total τ (1) with hh | hh
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (1/2) with hh | hh
        · 
          exact rcx3_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcx3_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact rcx3_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (3/2) with hh | hh
        · 
          exact rcx3_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (7/4) with hh | hh
            · 
              exact rcx3_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx3_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (3/2) with hh | hh
        · 
          exact rcx3_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          exact rcx3_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total τ (3) with hh | hh
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (5/2) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (9/4) with hh | hh
            · 
              exact rcx3_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (9/4) with hh | hh
            · 
              exact rcx3_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (11/4) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (21/8) with hh | hh
                · 
                  exact rcx3_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx3_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (23/8) with hh | hh
                · 
                  exact rcx3_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (23/8) with hh | hh
                · 
                  exact rcx3_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (11/4) with hh | hh
            · 
              exact rcx3_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (5/2) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            exact rcx3_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx3_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (11/4) with hh | hh
            · 
              exact rcx3_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact rcx3_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (3/4) with hh | hh
      · 
        rcases le_total τ (7/2) with hh | hh
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (13/4) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (25/8) with hh | hh
                · 
                  exact rcx3_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    exact rcx3_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (25/8) with hh | hh
                · 
                  exact rcx3_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b31 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (27/8) with hh | hh
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (53/16) with hh | hh
                    · 
                      exact rcx3_b32 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b33 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b34 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (55/16) with hh | hh
                    · 
                      exact rcx3_b35 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b36 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b37 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (27/8) with hh | hh
                · 
                  exact rcx3_b38 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b39 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (13/4) with hh | hh
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                exact rcx3_b40 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx3_b41 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (27/8) with hh | hh
                · 
                  exact rcx3_b42 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b43 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx3_b44 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (5/8) with hh | hh
          · 
            rcases le_total τ (15/4) with hh | hh
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (29/8) with hh | hh
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (57/16) with hh | hh
                    · 
                      exact rcx3_b45 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b46 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    rcases le_total τ (57/16) with hh | hh
                    · 
                      exact rcx3_b47 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b48 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (59/16) with hh | hh
                    · 
                      exact rcx3_b49 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total σ (33/64) with hh | hh
                      · 
                        exact rcx3_b50 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact rcx3_b51 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    rcases le_total τ (59/16) with hh | hh
                    · 
                      exact rcx3_b52 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b53 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (29/8) with hh | hh
                · 
                  exact rcx3_b54 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (19/32) with hh | hh
                  · 
                    exact rcx3_b55 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b56 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (9/16) with hh | hh
              · 
                rcases le_total τ (31/8) with hh | hh
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (61/16) with hh | hh
                    · 
                      rcases le_total σ (33/64) with hh | hh
                      · 
                        exact rcx3_b57 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact rcx3_b58 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total σ (33/64) with hh | hh
                      · 
                        rcases le_total τ (123/32) with hh | hh
                        · 
                          exact rcx3_b59 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                        · 
                          exact rcx3_b60 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact rcx3_b61 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    rcases le_total τ (61/16) with hh | hh
                    · 
                      exact rcx3_b62 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b63 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (17/32) with hh | hh
                  · 
                    rcases le_total τ (63/16) with hh | hh
                    · 
                      rcases le_total σ (33/64) with hh | hh
                      · 
                        rcases le_total τ (125/32) with hh | hh
                        · 
                          exact rcx3_b64 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                        · 
                          exact rcx3_b65 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact rcx3_b66 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total σ (33/64) with hh | hh
                      · 
                        rcases le_total τ (127/32) with hh | hh
                        · 
                          exact rcx3_b67 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                        · 
                          exact rcx3_b68 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact rcx3_b69 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    rcases le_total τ (63/16) with hh | hh
                    · 
                      exact rcx3_b70 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b71 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (31/8) with hh | hh
                · 
                  rcases le_total σ (19/32) with hh | hh
                  · 
                    exact rcx3_b72 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b73 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (19/32) with hh | hh
                  · 
                    rcases le_total τ (63/16) with hh | hh
                    · 
                      exact rcx3_b74 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      exact rcx3_b75 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact rcx3_b76 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (15/4) with hh | hh
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (29/8) with hh | hh
                · 
                  exact rcx3_b77 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b78 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact rcx3_b79 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (11/16) with hh | hh
              · 
                rcases le_total τ (31/8) with hh | hh
                · 
                  exact rcx3_b80 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b81 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                rcases le_total τ (31/8) with hh | hh
                · 
                  exact rcx3_b82 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  exact rcx3_b83 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        rcases le_total τ (7/2) with hh | hh
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (13/4) with hh | hh
            · 
              exact rcx3_b84 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b85 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (13/4) with hh | hh
            · 
              exact rcx3_b86 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b87 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (7/8) with hh | hh
          · 
            rcases le_total τ (15/4) with hh | hh
            · 
              exact rcx3_b88 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b89 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            rcases le_total τ (15/4) with hh | hh
            · 
              exact rcx3_b90 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact rcx3_b91 σ τ (by linarith) (by linarith) (by linarith) (by linarith)


theorem rc_full_shot_3 : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ (4) → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3 h4
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  exact zeta_ne_zero_E2 s (by linarith) hs1 (rcx3 s.re s.im h1.le h2.le h3.le h4)

end EM

#print axioms EM.rc_full_shot_3
