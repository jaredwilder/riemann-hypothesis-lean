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

namespace RB_T080_c6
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

theorem pt0 : ((9113203799/10000000000) ≤ Real.cos (869/2048) ∧ Real.cos (869/2048) ≤ (45566019/50000000)) ∧ ((82339581/200000000) ≤ Real.sin (869/2048) ∧ Real.sin (869/2048) ≤ (4116979051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((7820477011/10000000000) ≤ Real.cos (689/1024) ∧ Real.cos (689/1024) ≤ (1955119253/2500000000)) ∧ ((6232185757/10000000000) ≤ Real.sin (689/1024) ∧ Real.sin (689/1024) ≤ (3116092879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((6606431959/10000000000) ≤ Real.cos (1739/2048) ∧ Real.cos (1739/2048) ≤ (165160799/250000000)) ∧ ((7507000517/10000000000) ≤ Real.sin (1739/2048) ∧ Real.sin (1739/2048) ≤ (3753500259/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((9039430843/10000000000) ≤ Real.cos (905/2048) ∧ Real.cos (905/2048) ≤ (2259857711/2500000000)) ∧ ((4276527799/10000000000) ≤ Real.sin (905/2048) ∧ Real.sin (905/2048) ≤ (21382639/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((7647163489/10000000000) ≤ Real.cos (717/1024) ∧ Real.cos (717/1024) ≤ (764716349/1000000000)) ∧ ((6443670581/10000000000) ≤ Real.sin (717/1024) ∧ Real.sin (717/1024) ≤ (3221835291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((1585565499/2500000000) ≤ Real.cos (905/1024) ∧ Real.cos (905/1024) ≤ (6342261997/10000000000)) ∧ ((3865737729/5000000000) ≤ Real.sin (905/1024) ∧ Real.sin (905/1024) ≤ (7731475459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((1815333579/2000000000) ≤ Real.cos (887/2048) ∧ Real.cos (887/2048) ≤ (1134583487/1250000000)) ∧ ((1049228881/2500000000) ≤ Real.sin (887/2048) ∧ Real.sin (887/2048) ≤ (167876621/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((773454311/1000000000) ≤ Real.cos (703/1024) ∧ Real.cos (703/1024) ≤ (7734543111/10000000000)) ∧ ((6338520559/10000000000) ≤ Real.sin (703/1024) ∧ Real.sin (703/1024) ≤ (79231507/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((1295436003/2000000000) ≤ Real.cos (887/1024) ∧ Real.cos (887/1024) ≤ (404823751/625000000)) ∧ ((95235021/125000000) ≤ Real.sin (887/1024) ∧ Real.sin (887/1024) ≤ (7618801681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((8965029201/10000000000) ≤ Real.cos (235/512) ∧ Real.cos (235/512) ≤ (4482514601/5000000000)) ∧ ((553797281/1250000000) ≤ Real.sin (235/512) ∧ Real.sin (235/512) ≤ (4430378249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((7464884561/10000000000) ≤ Real.cos (1491/2048) ∧ Real.cos (1491/2048) ≤ (3732442281/5000000000)) ∧ ((3326991827/5000000000) ≤ Real.sin (1491/2048) ∧ Real.sin (1491/2048) ≤ (1330796731/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((3035235117/5000000000) ≤ Real.cos (1881/2048) ∧ Real.cos (1881/2048) ≤ (1214094047/2000000000)) ∧ ((7946659117/10000000000) ≤ Real.sin (1881/2048) ∧ Real.sin (1881/2048) ≤ (3973329559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((177715409/200000000) ≤ Real.cos (61/128) ∧ Real.cos (61/128) ≤ (8885770451/10000000000)) ∧ ((2293637041/5000000000) ≤ Real.sin (61/128) ∧ Real.sin (61/128) ≤ (4587274083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((7280171867/10000000000) ≤ Real.cos (1547/2048) ∧ Real.cos (1547/2048) ≤ (1820042967/2500000000)) ∧ ((428474299/625000000) ≤ Real.sin (1547/2048) ∧ Real.sin (1547/2048) ≤ (1371117757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((5791383299/10000000000) ≤ Real.cos (61/64) ∧ Real.cos (61/64) ≤ (57913833/100000000)) ∧ ((8152292897/10000000000) ≤ Real.sin (61/64) ∧ Real.sin (61/64) ≤ (4076146449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((559803287/1250000000) ≤ Real.cos (1133/1024) ∧ Real.cos (1133/1024) ≤ (4478426297/10000000000)) ∧ ((8941123973/10000000000) ≤ Real.sin (1133/1024) ∧ Real.sin (1133/1024) ≤ (4470561987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((8925744569/10000000000) ≤ Real.cos (479/1024) ∧ Real.cos (479/1024) ≤ (892574457/1000000000)) ∧ ((2254500159/5000000000) ≤ Real.sin (479/1024) ∧ Real.sin (479/1024) ≤ (4509000319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1474643461/2000000000) ≤ Real.cos (1519/2048) ∧ Real.cos (1519/2048) ≤ (3686608653/5000000000)) ∧ ((6755417571/10000000000) ≤ Real.sin (1519/2048) ∧ Real.sin (1519/2048) ≤ (1688854393/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/5) ≤ t) (h4 : t ≤ (5/8)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (5/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (435595/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (454261/1048576) := imul_nn (435595/1048576) (454261/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (869/2048) (9333/1048576) (by norm_num) hx2
  have hc2 : (9076199059/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9149847559/10000000000) := cos_encl2 _ (869/2048) (isub (9076199059/10000000000) (9149847559/10000000000) (imul_nn (4556421409/5000000000) (45566019/50000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-36643759/10000000000) (36643759/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1008925651/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (209904621/500000000) := sin_encl2 _ (869/2048) (iadd (1008925651/2500000000) (209904621/500000000) (imul_nn (4116815973/10000000000) (4116979051/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-81113369/10000000000) (81113369/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6280319427/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3234960391/5000000000) := imul_nn (6280319427/10000000000) (3234960391/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1396261877/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2968500319/10000000000) := imul_nn (1396261877/5000000000) (2968500319/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16280319427/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8234960391/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1396261877/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2968500319/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (691085/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (719987/1048576) := imul_nn (691085/1048576) (719987/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (689/1024) (14451/1048576) (by norm_num) hx3
  have hc3 : (773384517/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7906366177/10000000000) := cos_encl2 _ (689/1024) (isub (773384517/1000000000) (7906366177/10000000000) (imul_nn (1563946867/2000000000) (1955119253/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17177833/2000000000) (17177833/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3061907819/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3169982017/5000000000) := sin_encl2 _ (689/1024) (iadd (3061907819/5000000000) (3169982017/5000000000) (imul_nn (3115796957/5000000000) (3116092879/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-26944569/2500000000) (26944569/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (53930533/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4564743973/10000000000) := imul_nn (53930533/125000000) (4564743973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (683252657/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (366038101/1000000000) := imul_nn (683252657/2000000000) (366038101/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (20594762067/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4206932951/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6208787039/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6628881329/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (218045/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (227139/262144) := imul_nn (218045/262144) (227139/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1739/2048) (4547/262144) (by norm_num) hx4
  have hc4 : (6475225999/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6736644101/10000000000) := cos_encl2 _ (1739/2048) (isub (6475225999/10000000000) (6736644101/10000000000) (imul_nn (330271907/500000000) (165160799/250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-130212141/10000000000) (130212141/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7391279831/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7621591911/10000000000) := sin_encl2 _ (1739/2048) (iadd (7391279831/10000000000) (7621591911/10000000000) (imul_nn (938233903/1250000000) (3753500259/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-114591393/10000000000) (114591393/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3100347849/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1684161427/5000000000) := imul_nn (3100347849/10000000000) (1684161427/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3538955787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (762159373/2000000000) := imul_nn (3538955787/10000000000) (762159373/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (5923777479/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24402987609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4873871413/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5219839097/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2440298761/2000000000) (-11107082773/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1169729139/2000000000) (815599859/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (3100347849/2500000000) (1684161427/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3024271643/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1778201503/2000000000) := iadd (3024271643/5000000000) (1778201503/2000000000) (iadd (-635284811/1000000000) (-4582283901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14217065949/10000000000) (1906483407/1250000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5219839097/10000000000) (-4569254449/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3538955787/2500000000) (762159373/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1771566469/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1263176641/2000000000) := isub (1771566469/5000000000) (1263176641/2000000000) (isub (9393160199/5000000000) (20471706353/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3024271643/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1771566469/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (5/8) (4194305/8388608) (3024271643/5000000000) (1771566469/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (5/8) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5/8) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (113565/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (118115/262144) := imul_nn (113565/262144) (118115/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (905/2048) (2275/262144) (by norm_num) hx2
  have hc2 : (281311777/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9076544419/10000000000) := cos_encl2 _ (905/2048) (isub (281311777/312500000) (9076544419/10000000000) (imul_nn (9039090439/10000000000) (2259857711/2500000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1484543/400000000) (1484543/400000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (419791863/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (174199037/400000000) := sin_encl2 _ (905/2048) (iadd (419791863/1000000000) (174199037/400000000) (imul_nn (855273351/2000000000) (21382639/50000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-125517/16000000) (125517/16000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (24331879/39062500) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3209043811/5000000000) := imul_nn (24331879/39062500) (3209043811/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (290476991/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (615886747/2000000000) := imul_nn (290476991/1000000000) (615886747/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (63394379/39062500) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8209043811/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (290476991/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (615886747/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (719629/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (719629/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (717/1024) (14579/1048576) (by norm_num) hx3
  have hc3 : (236151063/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (241773557/312500000) := cos_encl2 _ (717/1024) (isub (236151063/312500000) (241773557/312500000) (imul_nn (152928487/200000000) (764716349/1000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-44795167/5000000000) (44795167/5000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6336724527/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6549993821/10000000000) := sin_encl2 _ (717/1024) (iadd (6336724527/10000000000) (6549993821/10000000000) (imul_nn (3221523883/5000000000) (3221835291/5000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-106323239/10000000000) (106323239/10000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4215694287/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4466818207/10000000000) := imul_nn (4215694287/10000000000) (4466818207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3535037733/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (18908209/50000000) := imul_nn (3535037733/10000000000) (18908209/50000000) hp3 hs3 (by norm_num)
  have hS3 : (20444655311/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20884905829/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6439807643/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1372215107/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (908521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944919/1048576) := imul_nn (908521/1048576) (944919/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (905/1024) (18199/1048576) (by norm_num) hx4
  have hc4 : (6207119901/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3238224429/5000000000) := cos_encl2 _ (905/1024) (isub (6207119901/10000000000) (3238224429/5000000000) (imul_nn (3170653381/5000000000) (6342261997/10000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-134186861/10000000000) (134186861/10000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1905058801/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1960387811/2500000000) := sin_encl2 _ (905/1024) (iadd (1905058801/2500000000) (1960387811/2500000000) (imul_nn (7730310989/10000000000) (7731475459/10000000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-22015157/2000000000) (22015157/2000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (11887913/40000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1619112601/5000000000) := imul_nn (11887913/40000000) (1619112601/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3648579961/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3920776557/10000000000) := imul_nn (3648579961/10000000000) (3920776557/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (23416633561/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24123131031/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2522096901/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2695463023/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3015391379/2500000000) (-10976546981/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1576310563/2500000000) (350410193/500000000) hT hI4 (by norm_num)
  have e3 := icmul (11887913/10000000) (1619112601/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (766448717/1250000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (8984557687/10000000000) := iadd (766448717/1250000000) (8984557687/10000000000) (iadd (-89942551/156250000) (-3968343121/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (585415839/400000000) (15680035171/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2695463023/5000000000) (-4728931689/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3648579961/2500000000) (3920776557/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (920305359/2500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6476641373/10000000000) := isub (920305359/2500000000) (6476641373/10000000000) (isub (1210270479/625000000) (21070961217/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (766448717/1250000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (920305359/2500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (13/20) (4194305/8388608) (766448717/1250000000) (920305359/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/5) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (27241/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29527/65536) := imul_nn (27241/65536) (29527/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (887/2048) (1143/65536) (by norm_num) hx2
  have hc2 : (900208987/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2287466361/2500000000) := cos_encl2 _ (887/2048) (isub (900208987/1000000000) (2287466361/2500000000) (imul_nn (4537643709/5000000000) (1134583487/1250000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-18299387/2500000000) (18299387/2500000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4037972899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2177609919/5000000000) := sin_encl2 _ (887/2048) (iadd (4037972899/10000000000) (2177609919/5000000000) (imul_nn (1049069303/2500000000) (167876621/400000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-158304313/10000000000) (158304313/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3047781753/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6331295963/10000000000) := imul_nn (3047781753/5000000000) (6331295963/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (170888931/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1506808267/5000000000) := imul_nn (170888931/625000000) (1506808267/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8047781753/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16331295963/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (170888931/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1506808267/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (690957/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (690957/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (703/1024) (28915/1048576) (by norm_num) hx3
  have hc3 : (7556814577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (395466547/500000000) := cos_encl2 _ (703/1024) (isub (7556814577/10000000000) (395466547/500000000) (imul_nn (3865801203/5000000000) (7734543111/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-174787829/10000000000) (174787829/10000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6122826789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6551804399/10000000000) := sin_encl2 _ (703/1024) (iadd (6122826789/10000000000) (6551804399/10000000000) (imul_nn (1584027657/2500000000) (79231507/125000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-213283839/10000000000) (213283839/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4073408433/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (551542799/1250000000) := imul_nn (4073408433/10000000000) (551542799/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1650217431/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (14620101/40000000) := imul_nn (1650217431/5000000000) (14620101/40000000) hp3 hs3 (by norm_num)
  have hS3 : (20168971939/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4148727671/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3017328879/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (833580223/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (871713/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944863/1048576) := imul_nn (871713/1048576) (944863/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (887/1024) (36575/1048576) (by norm_num) hx4
  have hc4 : (620749109/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6742928681/10000000000) := cos_encl2 _ (887/1024) (isub (620749109/1000000000) (6742928681/10000000000) (imul_nn (1294647951/2000000000) (404823751/625000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-53149733/2000000000) (53149733/2000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1477647753/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3922364927/5000000000) := sin_encl2 _ (887/1024) (iadd (1477647753/2000000000) (3922364927/5000000000) (imul_nn (3807083469/5000000000) (7618801681/10000000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-225928173/10000000000) (225928173/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1423073153/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1614263151/5000000000) := imul_nn (1423073153/5000000000) (1614263151/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3387521329/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (234754417/625000000) := imul_nn (3387521329/10000000000) (234754417/625000000) hp4 hs4 (by norm_num)
  have hS4 : (4603023649/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (23972164657/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9422179087/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1303089057/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11236952183/10000000000) (-1258639279/1250000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1413326863/2500000000) (6776063097/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1423073153/1250000000) (1614263151/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5800940493/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9621054073/10000000000) := iadd (5800940493/10000000000) (9621054073/10000000000) (iadd (-5583644731/10000000000) (-658610227/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13809070947/10000000000) (3895476757/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1221645991/2500000000) (-82444067/200000000) hM hI4 (by norm_num)
  have f3 := icmul (3387521329/2500000000) (234754417/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2906991609/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1729601419/2500000000) := isub (2906991609/10000000000) (1729601419/2500000000) (isub (17931274297/10000000000) (1279280687/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5800940493/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2906991609/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (13/20) (8032961/16777216) (5800940493/10000000000) (2906991609/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13/20) ≤ t) (h4 : t ≤ (27/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (27/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (235979/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245301/524288) := imul_nn (235979/524288) (245301/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (235/512) (4661/524288) (by norm_num) hx2
  have hc2 : (892528819/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4502207969/5000000000) := cos_encl2 _ (235/512) (isub (892528819/1000000000) (4502207969/5000000000) (imul_nn (4482337463/5000000000) (4482514601/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-2461671/625000000) (2461671/625000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4350502697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2255039361/5000000000) := sin_encl2 _ (235/512) (iadd (4350502697/10000000000) (2255039361/5000000000) (imul_nn (443020317/1000000000) (4430378249/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-79700473/10000000000) (79700473/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (771986991/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (397942817/625000000) := imul_nn (771986991/1250000000) (397942817/625000000) hp2 hc2 (by norm_num)
  have hi2 : (1505175593/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (797277/2500000) := imul_nn (1505175593/5000000000) (797277/2500000) hp2 hs2 (by norm_num)
  have hS2 : (2021986991/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1022942817/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1505175593/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (797277/2500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (388999/524288) := imul_nn (374393/524288) (388999/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1491/2048) (7303/524288) (by norm_num) hx3
  have hc3 : (921434323/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7557570343/10000000000) := cos_encl2 _ (1491/2048) (isub (921434323/1250000000) (7557570343/10000000000) (imul_nn (1492832073/2000000000) (3732442281/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-92685781/10000000000) (92685781/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (409334813/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6757964773/10000000000) := sin_encl2 _ (1491/2048) (iadd (409334813/625000000) (6757964773/10000000000) (imul_nn (3326669063/5000000000) (1330796731/2000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-51990559/5000000000) (51990559/5000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4112288721/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2181683273/5000000000) := imul_nn (4112288721/10000000000) (2181683273/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1826828991/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1524107/3906250) := imul_nn (1826828991/5000000000) (1524107/3906250) hp3 hs3 (by norm_num)
  have hS3 : (20288184649/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10365225809/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (416500573/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (44317637/62500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (472431/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490641/524288) := imul_nn (472431/524288) (490641/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1881/2048) (9105/524288) (by norm_num) hx4
  have hc4 : (1186309979/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620847517/1000000000) := cos_encl2 _ (1881/2048) (isub (1186309979/2000000000) (620847517/1000000000) (imul_nn (606955483/1000000000) (1214094047/2000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-27600987/2000000000) (27600987/2000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (196000963/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8052081389/10000000000) := sin_encl2 _ (1881/2048) (iadd (196000963/250000000) (8052081389/10000000000) (imul_nn (7945460791/10000000000) (3973329559/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-105422271/10000000000) (105422271/10000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2840034921/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1552119163/5000000000) := imul_nn (2840034921/10000000000) (1552119163/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (938455529/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (805208331/2000000000) := imul_nn (938455529/2500000000) (805208331/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2312821957/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2979336243/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2604457821/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (444674543/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2979336243/2500000000) (-10841352923/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (3385795167/5000000000) (3751941457/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (2840034921/2500000000) (1552119163/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3107192523/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1815896659/2000000000) := iadd (3107192523/5000000000) (1815896659/2000000000) (iadd (-2572877319/5000000000) (-3337470009/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11744799/7812500) (16088415713/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1389607947/2500000000) (-2441679207/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (938455529/625000000) (805208331/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1906267257/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6631559037/10000000000) := isub (1906267257/5000000000) (6631559037/10000000000) (isub (9958350567/5000000000) (21646847501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3107192523/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1906267257/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (27/40) (4194305/8388608) (3107192523/5000000000) (1906267257/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (27/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508823/1048576) := imul_nn (490601/1048576) (508823/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (61/128) (9111/1048576) (by norm_num) hx2
  have hc2 : (4422788267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (446281447/500000000) := cos_encl2 _ (61/128) (isub (4422788267/5000000000) (446281447/500000000) (imul_nn (8885435023/10000000000) (8885770451/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-39858489/10000000000) (39858489/10000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509893109/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1166120473/2500000000) := sin_encl2 _ (61/128) (iadd (4509893109/10000000000) (1166120473/2500000000) (imul_nn (2293550459/5000000000) (4587274083/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-77207809/10000000000) (77207809/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3060369533/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3155687119/5000000000) := imul_nn (3060369533/5000000000) (3155687119/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1560321073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (659657511/2000000000) := imul_nn (1560321073/5000000000) (659657511/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (8060369533/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8155687119/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1560321073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (659657511/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806543/1048576) := imul_nn (777585/1048576) (806543/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1547/2048) (14479/1048576) (by norm_num) hx3
  have hc3 : (1796203533/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1474967111/2000000000) := cos_encl2 _ (1547/2048) (isub (1796203533/2500000000) (1474967111/2000000000) (imul_nn (7279477819/10000000000) (1820042967/2500000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-94663687/10000000000) (94663687/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754408777/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3478057611/5000000000) := sin_encl2 _ (1547/2048) (iadd (6754408777/10000000000) (3478057611/5000000000) (imul_nn (3427467607/5000000000) (1371117757/2000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-100526437/10000000000) (100526437/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4008157361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (532233067/1250000000) := imul_nn (4008157361/10000000000) (532233067/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (3768049217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (502014521/1250000000) := imul_nn (3768049217/10000000000) (502014521/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (20128896427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10284619387/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6888691363/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7314403723/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (981203/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017645/1048576) := imul_nn (981203/1048576) (1017645/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (61/64) (18221/1048576) (by norm_num) hx4
  have hc4 : (1412211837/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5933044877/10000000000) := cos_encl2 _ (61/64) (isub (1412211837/2500000000) (5933044877/10000000000) (imul_nn (231620357/400000000) (57913833/100000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-141661577/10000000000) (141661577/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (805042579/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1650585837/2000000000) := sin_encl2 _ (61/64) (iadd (805042579/1000000000) (1650585837/2000000000) (imul_nn (8151062077/10000000000) (4076146449/5000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-100636287/10000000000) (100636287/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (67616913/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1483261573/5000000000) := imul_nn (67616913/250000000) (1483261573/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1927277927/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4126465577/10000000000) := imul_nn (1927277927/5000000000) (4126465577/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22833572947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9193657/3906250) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10743247217/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (114408693/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp28 rp29 h1 h2
  have hx5 : (1139051/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1181333/1048576) := imul_nn (1139051/1048576) (1181333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1133/1024) (21141/1048576) (by norm_num) hx5
  have hc5 : (4297248453/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4658693919/10000000000) := cos_encl2 _ (1133/1024) (isub (4297248453/10000000000) (4658693919/10000000000) (imul_nn (179100643/400000000) (4478426297/10000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-90133811/5000000000) (90133811/5000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (8849014359/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9031416343/10000000000) := sin_encl2 _ (1133/1024) (iadd (8849014359/10000000000) (9031416343/10000000000) (imul_nn (1117413341/1250000000) (4470561987/5000000000) pt27.2 hd5.1 (by norm_num)) (imul_px (-90292369/10000000000) (90292369/10000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1827521419/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1041716033/5000000000) := imul_nn (1827521419/10000000000) (1041716033/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3763283287/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2019486871/5000000000) := imul_nn (3763283287/10000000000) (2019486871/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (12330547183/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12809596993/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1813316313/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (7739921521/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12809596993/10000000000) (-722492999/625000000) hM hS5 (by norm_num)
  have e2 := imul_nn (979190809/1000000000) (1083589013/1000000000) hT hI5 (by norm_num)
  have e3 := icmul (1827521419/2000000000) (1041716033/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (382494887/625000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2423290619/2500000000) := iadd (382494887/625000000) (2423290619/2500000000) (iadd (-3017688903/10000000000) (-361998927/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16646238697/10000000000) (17933435791/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7739921521/10000000000) (-6799936173/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3763283287/2000000000) (2019486871/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (40641327/125000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6856940877/10000000000) := isub (40641327/125000000) (6856940877/10000000000) (isub (2344617487/1000000000) (25071638/9765625) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (382494887/625000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (40641327/125000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (7/10) (3751501/8388608) (382494887/625000000) (40641327/125000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13/20) ≤ t) (h4 : t ≤ (27/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (27/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (235979/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245301/524288) := imul_nn (235979/524288) (245301/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (235/512) (4661/524288) (by norm_num) hx2
  have hc2 : (892528819/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4502207969/5000000000) := cos_encl2 _ (235/512) (isub (892528819/1000000000) (4502207969/5000000000) (imul_nn (4482337463/5000000000) (4482514601/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-2461671/625000000) (2461671/625000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4350502697/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2255039361/5000000000) := sin_encl2 _ (235/512) (iadd (4350502697/10000000000) (2255039361/5000000000) (imul_nn (443020317/1000000000) (4430378249/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-79700473/10000000000) (79700473/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (755444871/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6230651437/10000000000) := imul_nn (755444871/1250000000) (6230651437/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (368230681/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3120771927/10000000000) := imul_nn (368230681/1250000000) (3120771927/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2005444871/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16230651437/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (368230681/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3120771927/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (388999/524288) := imul_nn (374393/524288) (388999/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1491/2048) (7303/524288) (by norm_num) hx3
  have hc3 : (921434323/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7557570343/10000000000) := cos_encl2 _ (1491/2048) (isub (921434323/1250000000) (7557570343/10000000000) (imul_nn (1492832073/2000000000) (3732442281/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-92685781/10000000000) (92685781/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (409334813/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6757964773/10000000000) := sin_encl2 _ (1491/2048) (iadd (409334813/625000000) (6757964773/10000000000) (imul_nn (3326669063/5000000000) (1330796731/2000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-51990559/5000000000) (51990559/5000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3973503177/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (263506707/625000000) := imul_nn (3973503177/10000000000) (263506707/625000000) hp3 hc3 (by norm_num)
  have hi3 : (3530350757/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1885017499/5000000000) := imul_nn (3530350757/10000000000) (1885017499/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4003412429/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20446758749/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1295239241/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (275632277/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2396104541/2500000000) (-547341543/625000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4209527533/10000000000) (186051787/400000000) hT hI3 (by norm_num)
  have e3 := icmul (11920509531/10000000000) (790520121/625000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (65456189/100000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8542151923/10000000000) := iadd (65456189/100000000) (8542151923/10000000000) (iadd (-5374890631/10000000000) (-4106170013/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6505545197/5000000000) (3450390539/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3230065747/10000000000) (-2833335839/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10591052271/10000000000) (5655052497/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4534321239/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (402535977/625000000) := isub (4534321239/10000000000) (402535977/625000000) (isub (15844426233/10000000000) (17031627903/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (65456189/100000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4534321239/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (27/40) (9359429/16777216) (65456189/100000000) (4534321239/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (490601/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508823/1048576) := imul_nn (490601/1048576) (508823/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (61/128) (9111/1048576) (by norm_num) hx2
  have hc2 : (4422788267/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (446281447/500000000) := cos_encl2 _ (61/128) (isub (4422788267/5000000000) (446281447/500000000) (imul_nn (8885435023/10000000000) (8885770451/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-39858489/10000000000) (39858489/10000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4509893109/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1166120473/2500000000) := sin_encl2 _ (61/128) (iadd (4509893109/10000000000) (1166120473/2500000000) (imul_nn (2293550459/5000000000) (4587274083/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-77207809/10000000000) (77207809/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2994792003/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6176134373/10000000000) := imul_nn (2994792003/5000000000) (6176134373/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (610754619/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1613805993/5000000000) := imul_nn (610754619/2000000000) (1613805993/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7994792003/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16176134373/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (610754619/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1613805993/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (777585/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806543/1048576) := imul_nn (777585/1048576) (806543/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1547/2048) (14479/1048576) (by norm_num) hx3
  have hc3 : (1796203533/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1474967111/2000000000) := cos_encl2 _ (1547/2048) (isub (1796203533/2500000000) (1474967111/2000000000) (imul_nn (7279477819/10000000000) (1820042967/2500000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-94663687/10000000000) (94663687/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6754408777/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3478057611/5000000000) := sin_encl2 _ (1547/2048) (iadd (6754408777/10000000000) (3478057611/5000000000) (imul_nn (3427467607/5000000000) (1371117757/2000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-100526437/10000000000) (100526437/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (30256923/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4114165889/10000000000) := imul_nn (30256923/78125000) (4114165889/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (910220351/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (776115257/2000000000) := imul_nn (910220351/2500000000) (776115257/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (397249403/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10145150131/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6694654499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7108188271/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1188884781/1250000000) (-868983069/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2259445893/5000000000) (497573179/1000000000) hT hI3 (by norm_num)
  have e3 := icmul (90770769/78125000) (12342497667/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (662647197/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8628398767/10000000000) := iadd (662647197/1000000000) (8628398767/10000000000) (iadd (-2496093231/5000000000) (-37140989/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13407167351/10000000000) (1775401273/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3331963253/10000000000) (-2928911343/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (2730661053/2500000000) (2328345771/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4694349839/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (264501169/400000000) := isub (4694349839/10000000000) (264501169/400000000) (isub (8168039347/5000000000) (17535173437/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (662647197/1000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4694349839/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (7/10) (9359429/16777216) (662647197/1000000000) (4694349839/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/5) ≤ t) (h4 : t ≤ (13/20)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/5) ≤ t ∧ t ≤ (13/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (27241/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (29527/65536) := imul_nn (27241/65536) (29527/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (887/2048) (1143/65536) (by norm_num) hx2
  have hc2 : (900208987/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2287466361/2500000000) := cos_encl2 _ (887/2048) (isub (900208987/1000000000) (2287466361/2500000000) (imul_nn (4537643709/5000000000) (1134583487/1250000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-18299387/2500000000) (18299387/2500000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4037972899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2177609919/5000000000) := sin_encl2 _ (887/2048) (iadd (4037972899/10000000000) (2177609919/5000000000) (imul_nn (1049069303/2500000000) (167876621/400000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-158304313/10000000000) (158304313/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (36482073/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6195629153/10000000000) := imul_nn (36482073/62500000) (6195629153/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2618300847/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1474520427/5000000000) := imul_nn (2618300847/10000000000) (1474520427/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (98982073/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16195629153/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2618300847/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1474520427/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp32 rp33 h1 h2
  have hx3 : (690957/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (748787/1048576) := imul_nn (690957/1048576) (748787/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (703/1024) (28915/1048576) (by norm_num) hx3
  have hc3 : (7556814577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (395466547/500000000) := cos_encl2 _ (703/1024) (isub (7556814577/10000000000) (395466547/500000000) (imul_nn (3865801203/5000000000) (7734543111/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-174787829/10000000000) (174787829/10000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6122826789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6551804399/10000000000) := sin_encl2 _ (703/1024) (iadd (6122826789/10000000000) (6551804399/10000000000) (imul_nn (1584027657/2500000000) (79231507/125000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-213283839/10000000000) (213283839/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (950775183/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4263430423/10000000000) := imul_nn (950775183/2500000000) (4263430423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (770355247/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3531671947/10000000000) := imul_nn (770355247/2500000000) (3531671947/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4910058103/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2557382447/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1139944367/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6480712801/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4 : (871713/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (944863/1048576) := imul_nn (871713/1048576) (944863/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (887/1024) (36575/1048576) (by norm_num) hx4
  have hc4 : (620749109/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6742928681/10000000000) := cos_encl2 _ (887/1024) (isub (620749109/1000000000) (6742928681/10000000000) (imul_nn (1294647951/2000000000) (404823751/625000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-53149733/2000000000) (53149733/2000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1477647753/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3922364927/5000000000) := sin_encl2 _ (887/1024) (iadd (1477647753/2000000000) (3922364927/5000000000) (imul_nn (3807083469/5000000000) (7618801681/10000000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-225928173/10000000000) (225928173/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (40780119/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (96613983/312500000) := imul_nn (40780119/156250000) (96613983/312500000) hp4 hc4 (by norm_num)
  have hi4 : (3106370691/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (449603211/1250000000) := imul_nn (3106370691/10000000000) (449603211/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (5562540007/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2943838379/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4403046263/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10077538489/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10303434327/10000000000) (-834381001/1000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1056731103/2000000000) (3275200009/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (40780119/39062500) (96613983/78125000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1354982913/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1321647479/1250000000) := iadd (1354982913/2500000000) (1321647479/1250000000) (iadd (-1254944703/2500000000) (-224176249/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (834381001/625000000) (15307959571/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4408923089/10000000000) (-3302284697/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3106370691/2500000000) (449603211/312500000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2265077961/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (911424987/1250000000) := isub (2265077961/10000000000) (911424987/1250000000) (isub (16652380713/10000000000) (985844133/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1354982913/2500000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2265077961/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (13/20) (3846195/8388608) (1354982913/2500000000) (2265077961/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13/20) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2 : (472219/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (472219/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (479/1024) (18277/1048576) (by norm_num) hx2
  have hc2 : (4422897713/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9004337823/10000000000) := cos_encl2 _ (479/1024) (isub (4422897713/5000000000) (9004337823/10000000000) (imul_nn (8924388679/10000000000) (892574457/1000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-78593253/10000000000) (78593253/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (435273691/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2332289387/5000000000) := sin_encl2 _ (479/1024) (iadd (435273691/1000000000) (2332289387/5000000000) (imul_nn (901663073/2000000000) (4509000319/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-31115691/2000000000) (31115691/2000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5861384691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6097088341/10000000000) := imul_nn (5861384691/10000000000) (6097088341/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2884202523/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (157925821/500000000) := imul_nn (2884202523/10000000000) (157925821/500000000) hp2 hs2 (by norm_num)
  have hS2 : (15861384691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16097088341/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2884202523/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (157925821/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (374393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403335/524288) := imul_nn (374393/524288) (403335/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1519/2048) (14471/524288) (by norm_num) hx3
  have hc3 : (287358033/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3779837611/5000000000) := cos_encl2 _ (1519/2048) (isub (287358033/400000000) (3779837611/5000000000) (imul_nn (7370408741/10000000000) (3686608653/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-46614479/2500000000) (46614479/2500000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6549334379/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (869865941/1250000000) := sin_encl2 _ (1519/2048) (iadd (6549334379/10000000000) (869865941/1250000000) (imul_nn (1350568867/2000000000) (1688854393/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-50877489/2500000000) (50877489/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (748346081/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2037476341/5000000000) := imul_nn (748346081/2000000000) (2037476341/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3411193113/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3751126809/10000000000) := imul_nn (3411193113/10000000000) (3751126809/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2450389387/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20172041023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1573848909/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6909643229/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2206316987/2500000000) (-7963765507/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4092007163/10000000000) (4836750261/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (2245038243/2000000000) (6112429023/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (649193043/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (22744607/25000000) := iadd (649193043/1000000000) (22744607/25000000) (iadd (-946652157/2000000000) (-1563507623/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3185506203/2500000000) (14120428717/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3022968913/10000000000) (-2557504477/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10233579339/10000000000) (11253380427/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2023074431/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6909818291/10000000000) := isub (2023074431/5000000000) (6909818291/10000000000) (isub (15299529289/10000000000) (1714339763/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (649193043/1000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2023074431/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (19/32) (7/10) (4521779/8388608) (649193043/1000000000) (2023074431/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13/20) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/20) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (472219/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (472219/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (479/1024) (18277/1048576) (by norm_num) hx2
  have hc2 : (4422897713/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9004337823/10000000000) := cos_encl2 _ (479/1024) (isub (4422897713/5000000000) (9004337823/10000000000) (imul_nn (8924388679/10000000000) (892574457/1000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-78593253/10000000000) (78593253/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (435273691/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2332289387/5000000000) := sin_encl2 _ (479/1024) (iadd (435273691/1000000000) (2332289387/5000000000) (imul_nn (901663073/2000000000) (4509000319/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-31115691/2000000000) (31115691/2000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (179243353/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5966440447/10000000000) := imul_nn (179243353/312500000) (5966440447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2822400007/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (772708999/2500000000) := imul_nn (2822400007/10000000000) (772708999/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (491743353/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15966440447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2822400007/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (772708999/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-202698951/312500000) (-1475230059/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (458640001/2500000000) (1081792599/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (179243353/156250000) (5966440447/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1704942041/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (32013851/39062500) := iadd (1704942041/2500000000) (32013851/39062500) (iadd (-1162951607/2500000000) (-1868667519/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5114130871/5000000000) (11176508313/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-313913031/2500000000) (-529200001/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (2822400007/5000000000) (772708999/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (638123719/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6787360423/10000000000) := isub (638123719/1250000000) (6787360423/10000000000) (isub (705416359/625000000) (12432160437/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1704942041/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (638123719/1250000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (19/32) (5/8) (7/10) (11116893/16777216) (1704942041/2500000000) (638123719/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/5) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (13/20) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (5/8) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (27/40) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        rcases le_total t (27/40) with g7 | g7
        · 
          exact bx5 σ t g5 g1 g2 g7
        · 
          exact bx6 σ t g5 g1 g7 h4
  · 
    rcases le_total t (13/20) with g8 | g8
    · 
      exact bx7 σ t g1 h2 h3 g8
    · 
      rcases le_total σ (19/32) with g9 | g9
      · 
        exact bx8 σ t g1 g9 g8 h4
      · 
        exact bx9 σ t g9 h2 g8 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (3/5) ≤ |s.im| → |s.im| ≤ (7/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T080_c6
end EM

#print axioms EM.RB_T080_c6.zeta_ne_zero_rect
