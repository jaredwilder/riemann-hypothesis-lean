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

namespace RB_T100_c12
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

theorem pt0 : ((2162820223/2500000000) ≤ Real.cos (269/512) ∧ Real.cos (269/512) ≤ (8651280893/10000000000)) ∧ ((1003101967/2000000000) ≤ Real.sin (269/512) ∧ Real.sin (269/512) ≤ (1253877459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((1682535947/2500000000) ≤ Real.cos (1705/2048) ∧ Real.cos (1705/2048) ≤ (6730143789/10000000000)) ∧ ((924536747/1250000000) ≤ Real.sin (1705/2048) ∧ Real.sin (1705/2048) ≤ (7396293977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4968932217/10000000000) ≤ Real.cos (269/256) ∧ Real.cos (269/256) ≤ (2484466109/5000000000)) ∧ ((4339058441/5000000000) ≤ Real.sin (269/256) ∧ Real.sin (269/256) ≤ (8678116883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((107469537/312500000) ≤ Real.cos (1249/1024) ∧ Real.cos (1249/1024) ≤ (687805037/2000000000)) ∧ ((1878010711/2000000000) ≤ Real.sin (1249/1024) ∧ Real.sin (1249/1024) ≤ (2347513389/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((8596905231/10000000000) ≤ Real.cos (549/1024) ∧ Real.cos (549/1024) ≤ (537306577/625000000)) ∧ ((5108152351/10000000000) ≤ Real.sin (549/1024) ∧ Real.sin (549/1024) ≤ (159629761/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((1650691411/2500000000) ≤ Real.cos (435/512) ∧ Real.cos (435/512) ≤ (1320553129/2000000000)) ∧ ((7510225419/10000000000) ≤ Real.sin (435/512) ∧ Real.sin (435/512) ≤ (375511271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((478135591/1000000000) ≤ Real.cos (549/512) ∧ Real.cos (549/512) ≤ (4781355911/10000000000)) ∧ ((4391430167/5000000000) ≤ Real.sin (549/512) ∧ Real.sin (549/512) ≤ (1756572067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((3204148749/10000000000) ≤ Real.cos (2549/2048) ∧ Real.cos (2549/2048) ≤ (2563319/8000000)) ∧ ((9472773131/10000000000) ≤ Real.sin (2549/2048) ∧ Real.sin (2549/2048) ≤ (2368193283/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((1839997487/10000000000) ≤ Real.cos (1419/1024) ∧ Real.cos (1419/1024) ≤ (114999843/625000000)) ∧ ((1228657863/1250000000) ≤ Real.sin (1419/1024) ∧ Real.sin (1419/1024) ≤ (1965852581/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp17 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt19 : ((431210873/500000000) ≤ Real.cos (1087/2048) ∧ Real.cos (1087/2048) ≤ (8624217461/10000000000)) ∧ ((1265476027/2500000000) ≤ Real.sin (1087/2048) ∧ Real.sin (1087/2048) ≤ (5061904109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp20 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt22 : ((416554887/625000000) ≤ Real.cos (1723/2048) ∧ Real.cos (1723/2048) ≤ (6664878193/10000000000)) ∧ ((3727579599/5000000000) ≤ Real.sin (1723/2048) ∧ Real.sin (1723/2048) ≤ (7455159199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((60942817/125000000) ≤ Real.cos (1087/1024) ∧ Real.cos (1087/1024) ≤ (4875425361/10000000000)) ∧ ((4365496179/5000000000) ≤ Real.sin (1087/1024) ∧ Real.sin (1087/1024) ≤ (8730992359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp26 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt28 : ((331954159/1000000000) ≤ Real.cos (631/512) ∧ Real.cos (631/512) ≤ (3319541591/10000000000)) ∧ ((943295519/1000000000) ≤ Real.sin (631/512) ∧ Real.sin (631/512) ≤ (9432955191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((4270768771/5000000000) ≤ Real.cos (35/64) ∧ Real.cos (35/64) ≤ (8541537543/10000000000)) ∧ ((5200205419/10000000000) ≤ Real.sin (35/64) ∧ Real.sin (35/64) ≤ (260010271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((51787673/80000000) ≤ Real.cos (1775/2048) ∧ Real.cos (1775/2048) ≤ (3236729563/5000000000)) ∧ ((7621963457/10000000000) ≤ Real.sin (1775/2048) ∧ Real.sin (1775/2048) ≤ (3810981729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((2295786359/5000000000) ≤ Real.cos (35/32) ∧ Real.cos (35/32) ≤ (4591572719/10000000000)) ∧ ((2220887491/2500000000) ≤ Real.sin (35/32) ∧ Real.sin (35/32) ≤ (1776709993/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((592524437/2000000000) ≤ Real.cos (2601/2048) ∧ Real.cos (2601/2048) ≤ (1481311093/5000000000)) ∧ ((9551066421/10000000000) ≤ Real.sin (2601/2048) ∧ Real.sin (2601/2048) ≤ (4775533211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((1565751847/10000000000) ≤ Real.cos (2895/2048) ∧ Real.cos (2895/2048) ≤ (195718981/1250000000)) ∧ ((395066417/400000000) ≤ Real.sin (2895/2048) ∧ Real.sin (2895/2048) ≤ (4938330213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1060648027/1250000000) ≤ Real.cos (571/1024) ∧ Real.cos (571/1024) ≤ (8485184217/10000000000)) ∧ ((5291658417/10000000000) ≤ Real.sin (571/1024) ∧ Real.sin (571/1024) ≤ (2645829209/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((1267697221/2000000000) ≤ Real.cos (1811/2048) ∧ Real.cos (1811/2048) ≤ (3169243053/5000000000)) ∧ ((483410709/625000000) ≤ Real.sin (1811/2048) ∧ Real.sin (1811/2048) ≤ (1546914269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((4395284879/10000000000) ≤ Real.cos (2285/2048) ∧ Real.cos (2285/2048) ≤ (54941061/125000000)) ∧ ((8982286503/10000000000) ≤ Real.sin (2285/2048) ∧ Real.sin (2285/2048) ≤ (1122785813/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((1361942137/5000000000) ≤ Real.cos (663/512) ∧ Real.cos (663/512) ≤ (108955371/400000000)) ∧ ((9621873749/10000000000) ≤ Real.sin (663/512) ∧ Real.sin (663/512) ≤ (7697499/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((1285451269/10000000000) ≤ Real.cos (2953/2048) ∧ Real.cos (2953/2048) ≤ (128545127/1000000000)) ∧ ((1983407321/2000000000) ≤ Real.sin (2953/2048) ∧ Real.sin (2953/2048) ≤ (4958518303/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((24391693/5000000000) ≤ Real.cos (3207/2048) ∧ Real.cos (3207/2048) ≤ (48783387/10000000000)) ∧ ((624992563/625000000) ≤ Real.sin (3207/2048) ∧ Real.sin (3207/2048) ≤ (9999881009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((53209273/62500000) ≤ Real.cos (1131/2048) ∧ Real.cos (1131/2048) ≤ (8513483681/10000000000)) ∧ ((1311501897/2500000000) ≤ Real.sin (1131/2048) ∧ Real.sin (1131/2048) ≤ (5246007589/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((3203110023/5000000000) ≤ Real.cos (1793/2048) ∧ Real.cos (1793/2048) ≤ (6406220047/10000000000)) ∧ ((3839281987/5000000000) ≤ Real.sin (1793/2048) ∧ Real.sin (1793/2048) ≤ (307142559/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((1123970219/2500000000) ≤ Real.cos (1131/1024) ∧ Real.cos (1131/1024) ≤ (4495880877/10000000000)) ∧ ((4466179999/5000000000) ≤ Real.sin (1131/1024) ∧ Real.sin (1131/1024) ≤ (8932359999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((22196351/78125000) ≤ Real.cos (2627/2048) ∧ Real.cos (2627/2048) ≤ (2841132929/10000000000)) ∧ ((4793953579/5000000000) ≤ Real.sin (2627/2048) ∧ Real.sin (2627/2048) ≤ (9587907159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((494748067/2500000000) ≤ Real.cos (2809/2048) ∧ Real.cos (2809/2048) ≤ (1978992269/10000000000)) ∧ ((4901111853/5000000000) ≤ Real.sin (2809/2048) ∧ Real.sin (2809/2048) ≤ (9802223707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((50034351/2500000000) ≤ Real.cos (397/256) ∧ Real.cos (397/256) ≤ (40027481/2000000000)) ∧ ((199959941/200000000) ≤ Real.sin (397/256) ∧ Real.sin (397/256) ≤ (9997997051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 10 16 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 9 16 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/4) ≤ t) (h4 : t ≤ (49/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (49/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (545113/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (556711/1048576) := imul_nn (545113/1048576) (556711/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (269/512) (5799/1048576) (by norm_num) hx2
  have hc2 : (862341103/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1735803691/2000000000) := cos_encl2 _ (269/512) (isub (862341103/1000000000) (1735803691/2000000000) (imul_nn (540696787/625000000) (8651280893/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-13868781/5000000000) (13868781/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (248379423/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5063354511/10000000000) := sin_encl2 _ (269/512) (iadd (248379423/500000000) (5063354511/10000000000) (imul_nn (1003086627/2000000000) (1253877459/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-1913787/400000000) (1913787/400000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5967010581/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6136994251/10000000000) := imul_nn (5967010581/10000000000) (6136994251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3437346637/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (716066631/2000000000) := imul_nn (3437346637/10000000000) (716066631/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15967010581/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16136994251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3437346637/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (716066631/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (13499/16384) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (13781/16384) := imul_nn (13499/16384) (13781/16384) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1705/2048) (141/16384) (by norm_num) hx3
  have hc3 : (6666242373/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3396897989/5000000000) := cos_encl2 _ (1705/2048) (isub (6666242373/10000000000) (3396897989/5000000000) (imul_nn (3364947281/5000000000) (6730143789/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-63652189/10000000000) (63652189/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338100753/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3727106653/5000000000) := sin_encl2 _ (1705/2048) (iadd (7338100753/10000000000) (3727106653/5000000000) (imul_nn (3698010041/5000000000) (7396293977/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-57919329/10000000000) (57919329/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3718864253/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1961200541/5000000000) := imul_nn (3718864253/10000000000) (1961200541/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (127927207/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (860738663/2000000000) := imul_nn (127927207/312500000) (860738663/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (9842937417/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20059395333/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7531017261/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (788402647/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (556711/524288) := imul_nn (545113/524288) (556711/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (269/256) (5799/524288) (by norm_num) hx4
  have hc4 : (1218160523/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2532459197/5000000000) := cos_encl2 _ (269/256) (isub (1218160523/2500000000) (2532459197/5000000000) (imul_nn (1242157067/2500000000) (2484466109/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-187473/19531250) (187473/19531250) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311313051/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (349323073/400000000) := sin_encl2 _ (269/256) (iadd (4311313051/5000000000) (349323073/400000000) (imul_nn (2169396511/2500000000) (8678116883/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-27479971/5000000000) (27479971/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (36453567/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2532459801/10000000000) := imul_nn (36453567/156250000) (2532459801/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (825705243/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2183269727/5000000000) := imul_nn (825705243/2000000000) (2183269727/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (11009451561/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11295927567/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2914885869/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3062641481/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1265713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1292239/1048576) := imul_nn (1265713/1048576) (1292239/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1249/1024) (13263/1048576) (by norm_num) hx5
  have hc5 : (3319979217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (889449013/2500000000) := cos_encl2 _ (1249/1024) (isub (3319979217/10000000000) (889449013/2500000000) (imul_nn (859687521/2500000000) (687805037/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-118770867/10000000000) (118770867/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9345803619/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (188671047/200000000) := sin_encl2 _ (1249/1024) (iadd (9345803619/10000000000) (188671047/200000000) (imul_nn (9389302413/10000000000) (2347513389/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-21749397/5000000000) (21749397/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1411911179/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (795547691/5000000000) := imul_nn (1411911179/10000000000) (795547691/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (397455639/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2109407251/5000000000) := imul_nn (397455639/1000000000) (2109407251/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (23430814301/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6045737629/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7817049933/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8234690213/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-6045737629/5000000000) (-10983194203/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11725574899/10000000000) (12609369389/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1411911179/2000000000) (795547691/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (418353471/625000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (74856657/78125000) := iadd (418353471/625000000) (74856657/78125000) (iadd (-365900359/10000000000) (813087593/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (702924429/400000000) (18515071489/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8234690213/10000000000) (-916060539/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (397455639/200000000) (2109407251/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3807522527/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (859622469/1250000000) := isub (3807522527/10000000000) (859622469/1250000000) (isub (24901595037/10000000000) (13374880851/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (418353471/625000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3807522527/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (49/64) (3751501/8388608) (418353471/625000000) (3807522527/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (49/64) ≤ t) (h4 : t ≤ (25/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/64) ≤ t ∧ t ≤ (25/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (556469/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (567883/1048576) := imul_nn (556469/1048576) (567883/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (549/1024) (5707/1048576) (by norm_num) hx2
  have hc2 : (2142244043/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8624706961/10000000000) := cos_encl2 _ (549/1024) (isub (2142244043/2500000000) (8624706961/10000000000) (imul_nn (8596777901/10000000000) (537306577/625000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-27801729/10000000000) (27801729/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (506128701/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1030988407/2000000000) := sin_encl2 _ (549/1024) (iadd (506128701/1000000000) (1030988407/2000000000) (imul_nn (5108076693/10000000000) (159629761/312500000) pt12.2 hd2.1 (by norm_num)) (imul_px (-46789683/10000000000) (46789683/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (148233603/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (762323777/1250000000) := imul_nn (148233603/250000000) (762323777/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (3502181797/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3645095329/10000000000) := imul_nn (3502181797/10000000000) (3645095329/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (398233603/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2012323777/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3502181797/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3645095329/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (55111/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (56249/65536) := imul_nn (55111/65536) (56249/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (435/512) (569/65536) (by norm_num) hx3
  have hc3 : (3268655559/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6667971307/10000000000) := cos_encl2 _ (435/512) (isub (3268655559/5000000000) (6667971307/10000000000) (imul_nn (330125839/500000000) (1320553129/2000000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-32602831/5000000000) (32602831/5000000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1863153871/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7567552289/10000000000) := sin_encl2 _ (435/512) (iadd (1863153871/2500000000) (7567552289/10000000000) (imul_nn (7509942353/10000000000) (375511271/500000000) pt13.2 hd3.1 (by norm_num)) (imul_px (-57326869/10000000000) (57326869/10000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1823469/5000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3849756153/10000000000) := imul_nn (1823469/5000000) (3849756153/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4157554401/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2184564813/5000000000) := imul_nn (4157554401/10000000000) (2184564813/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (489407053/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19948346369/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3829868099/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1602844991/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1112939/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1135765/1048576) := imul_nn (1112939/1048576) (1135765/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (549/512) (11413/1048576) (by norm_num) hx4
  have hc4 : (146421173/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2438475533/5000000000) := cos_encl2 _ (549/512) (isub (146421173/312500000) (2438475533/5000000000) (imul_nn (4781072691/10000000000) (4781355911/10000000000) pt14.1 hd4.1 (by norm_num)) (imul_px (-19119031/2000000000) (19119031/2000000000) pt14.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (174605969/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1104362747/1250000000) := sin_encl2 _ (549/512) (iadd (174605969/200000000) (1104362747/1250000000) (imul_nn (8782340091/10000000000) (1756572067/2000000000) pt14.2 hd4.1 (by norm_num)) (imul_px (-52041641/10000000000) (52041641/10000000000) pt14.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (112170681/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (487695223/2000000000) := imul_nn (112170681/500000000) (487695223/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (522509987/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2208726021/5000000000) := imul_nn (522509987/1250000000) (2208726021/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1090984787/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5596705621/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5919908047/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12431676997/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (322931/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (329613/262144) := imul_nn (322931/262144) (329613/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2549/2048) (3341/262144) (by norm_num) hx5
  have hc5 : (1541579469/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3324878331/10000000000) := cos_encl2 _ (2549/2048) (isub (1541579469/5000000000) (3324878331/10000000000) (imul_nn (3203888519/10000000000) (2563319/8000000) pt15.1 hd5.1 (by norm_num)) (imul_px (-120729581/10000000000) (120729581/10000000000) pt15.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (471558361/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9513609699/10000000000) := sin_encl2 _ (2549/2048) (iadd (471558361/500000000) (9513609699/10000000000) (imul_nn (9472003787/10000000000) (2368193283/2500000000) pt15.2 hd5.1 (by norm_num)) (imul_px (-40836567/10000000000) (40836567/10000000000) pt15.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (655598467/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (148693137/1000000000) := imul_nn (655598467/5000000000) (148693137/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (501357447/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (17018469/40000000) := imul_nn (501357447/1250000000) (17018469/40000000) hp5 hs5 (by norm_num)
  have hS5 : (11565446337/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11936876927/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1585067567/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16686294247/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp17 rp18 h1 h2
  have hx6 : (719151/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (733905/524288) := imul_nn (719151/524288) (733905/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1419/1024) (7377/524288) (by norm_num) hx6
  have hc6 : (340302519/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1978300239/10000000000) := cos_encl2 _ (1419/1024) (isub (340302519/2000000000) (1978300239/10000000000) (imul_nn (919907673/5000000000) (114999843/625000000) pt16.1 hd6.1 (by norm_num)) (imul_px (-138302751/10000000000) (138302751/10000000000) pt16.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9802400203/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (985515261/1000000000) := sin_encl2 _ (1419/1024) (iadd (9802400203/10000000000) (985515261/1000000000) (imul_nn (2457072477/2500000000) (1965852581/2000000000) pt16.2 hd6.1 (by norm_num)) (imul_px (-5177941/2000000000) (5177941/2000000000) pt16.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (16420341/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (201909489/2500000000) := imul_nn (16420341/250000000) (201909489/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3783898033/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4023350527/10000000000) := imul_nn (3783898033/10000000000) (4023350527/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (11893853157/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2468139181/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19634573703/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10354822387/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2468139181/2000000000) (-5575243667/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (15032720491/10000000000) (808970499/500000000) hT hI6 (by norm_num)
  have e3 := icmul (49261023/125000000) (605728467/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3316453213/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4937375191/5000000000) := iadd (3316453213/5000000000) (4937375191/5000000000) (iadd (1346012293/5000000000) (2514461323/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9106231323/5000000000) (2410292169/1250000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10354822387/10000000000) (-9203706423/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11351694099/5000000000) (12070051581/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3276065907/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6933771541/10000000000) := isub (3276065907/10000000000) (6933771541/10000000000) (isub (27416169069/10000000000) (29637159739/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3316453213/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3276065907/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (25/32) (856159/2097152) (3316453213/5000000000) (3276065907/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (25/32)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (25/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2 : (545113/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (567975/1048576) := imul_nn (545113/1048576) (567975/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1087/2048) (11431/1048576) (by norm_num) hx2
  have hc2 : (85685229/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4339699781/5000000000) := cos_encl2 _ (1087/2048) (isub (85685229/100000000) (4339699781/5000000000) (imul_nn (8623705001/10000000000) (8624217461/10000000000) pt19.1 hd2.1 (by norm_num)) (imul_px (-55182101/10000000000) (55182101/10000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4967586839/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1031184119/2000000000) := sin_encl2 _ (1087/2048) (iadd (4967586839/10000000000) (1031184119/2000000000) (imul_nn (202464133/400000000) (5061904109/10000000000) pt19.2 hd2.1 (by norm_num)) (imul_px (-47008243/5000000000) (47008243/5000000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (362623959/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3002877351/5000000000) := imul_nn (362623959/625000000) (3002877351/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (420461269/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1783832749/5000000000) := imul_nn (420461269/1250000000) (1783832749/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (987623959/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8002877351/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (420461269/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1783832749/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (900369/1048576) := imul_nn (863983/1048576) (900369/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1723/2048) (18193/1048576) (by norm_num) hx3
  have hc3 : (130690531/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6794226673/10000000000) := cos_encl2 _ (1723/2048) (isub (130690531/200000000) (6794226673/10000000000) (imul_nn (666387503/1000000000) (6664878193/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-202107/15625000) (202107/15625000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3669200069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892699037/2500000000) := sin_encl2 _ (1723/2048) (iadd (3669200069/5000000000) (1892699037/2500000000) (imul_nn (7454037087/10000000000) (7455159199/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-115636949/10000000000) (115636949/10000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (176117829/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3790264259/10000000000) := imul_nn (176117829/500000000) (3790264259/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1977837401/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4223485531/10000000000) := imul_nn (1977837401/5000000000) (4223485531/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4831084981/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19796018961/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3659682477/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7791151029/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp26 rp27 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (567975/524288) := imul_nn (545113/524288) (567975/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1087/1024) (11431/524288) (by norm_num) hx4
  have hc4 : (4683905579/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2532893167/5000000000) := cos_encl2 _ (1087/1024) (isub (4683905579/10000000000) (2532893167/5000000000) (imul_nn (609283319/1250000000) (4875425361/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-190360973/10000000000) (190360973/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2155654681/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4418645391/5000000000) := sin_encl2 _ (1087/1024) (iadd (2155654681/2500000000) (4418645391/5000000000) (imul_nn (8728917147/10000000000) (8730992359/10000000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-106298423/10000000000) (106298423/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (536894873/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2425507549/10000000000) := imul_nn (536894873/2500000000) (2425507549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (790697371/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2115655309/5000000000) := imul_nn (790697371/2000000000) (2115655309/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2683989927/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2222152651/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11272851809/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12022461647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp29 rp30 h1 h2
  have hx5 : (1265713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1318863/1048576) := imul_nn (1265713/1048576) (1318863/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (631/512) (26575/1048576) (by norm_num) hx5
  have hc5 : (3079407671/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3558609417/10000000000) := cos_encl2 _ (631/512) (isub (3079407671/10000000000) (3558609417/10000000000) (imul_nn (3318475497/10000000000) (3319541591/10000000000) pt28.1 hd5.1 (by norm_num)) (imul_px (-119533913/5000000000) (119533913/5000000000) pt28.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9345795621/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1903417061/2000000000) := sin_encl2 _ (631/512) (iadd (9345795621/10000000000) (1903417061/2000000000) (imul_nn (1885985147/2000000000) (9432955191/10000000000) pt28.2 hd5.1 (by norm_num)) (imul_px (-42065057/5000000000) (42065057/5000000000) pt28.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (622682097/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1513396203/10000000000) := imul_nn (622682097/5000000000) (1513396203/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1889798377/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (63240647/156250000) := imul_nn (1889798377/5000000000) (63240647/156250000) hp5 hs5 (by norm_num)
  have hS5 : (2271728361/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23734922713/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15052448563/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3213972611/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5562872511/5000000000) (-9938811579/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (5644668211/5000000000) (392330641/312500000) hT hI5 (by norm_num)
  have e3 := icmul (622682097/1000000000) (1513396203/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (639041237/1000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2545687487/2500000000) := iadd (639041237/1000000000) (2545687487/2500000000) (iadd (817957/50000000) (2615768933/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17037962707/10000000000) (1854290837/1000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1883187077/2500000000) (-3292723123/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (1889798377/1000000000) (63240647/31250000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3386401913/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1794418227/2500000000) := isub (3386401913/10000000000) (1794418227/2500000000) (isub (23623408953/10000000000) (13037828339/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (639041237/1000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3386401913/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (25/32) (7134971/16777216) (639041237/1000000000) (3386401913/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (25/32) ≤ t) (h4 : t ≤ (51/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25/32) ≤ t ∧ t ≤ (51/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (567697/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (579183/1048576) := imul_nn (567697/1048576) (579183/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (35/64) (5743/1048576) (by norm_num) hx2
  have hc2 : (8512928157/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8570018817/10000000000) := cos_encl2 _ (35/64) (isub (8512928157/10000000000) (8570018817/10000000000) (imul_nn (8541409431/10000000000) (8541537543/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-14240637/5000000000) (14240637/5000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1030669167/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (20496043/39062500) := sin_encl2 _ (35/64) (iadd (1030669167/2000000000) (20496043/39062500) (imul_nn (5200127423/10000000000) (260010271/500000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-11695397/2500000000) (11695397/2500000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1472640357/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (121198397/200000000) := imul_nn (1472640357/2500000000) (121198397/200000000) hp2 hc2 (by norm_num)
  have hi2 : (3565882343/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3710180969/10000000000) := imul_nn (3565882343/10000000000) (3710180969/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3972640357/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (321198397/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3565882343/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3710180969/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (899617/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (917983/1048576) := imul_nn (899617/1048576) (917983/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1775/2048) (9183/1048576) (by norm_num) hx3
  have hc3 : (6406460841/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6540209167/10000000000) := cos_encl2 _ (1775/2048) (isub (6406460841/10000000000) (6540209167/10000000000) (imul_nn (3236605441/5000000000) (3236729563/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-66750041/10000000000) (66750041/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7564979263/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7678655367/10000000000) := sin_encl2 _ (1775/2048) (iadd (7564979263/10000000000) (7678655367/10000000000) (imul_nn (1905417793/2500000000) (3810981729/5000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-56691909/10000000000) (56691909/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (446742649/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (30207941/80000000) := imul_nn (446742649/1250000000) (30207941/80000000) hp3 hc3 (by norm_num)
  have hi3 : (4220238237/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4433275037/10000000000) := imul_nn (4220238237/10000000000) (4433275037/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (973225131/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (793436499/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (389306029/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4071728003/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (567697/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (579183/524288) := imul_nn (567697/524288) (579183/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (35/32) (5743/524288) (by norm_num) hx4
  have hc4 : (561748463/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2344441133/5000000000) := cos_encl2 _ (35/32) (isub (561748463/1250000000) (2344441133/5000000000) (imul_nn (4591297251/10000000000) (4591572719/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-97309547/10000000000) (97309547/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (110409017/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8933845609/10000000000) := sin_encl2 _ (35/32) (iadd (110409017/125000000) (8933845609/10000000000) (imul_nn (2220754251/2500000000) (1776709993/2000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-12573911/2500000000) (12573911/2500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2151728003/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (586110423/2500000000) := imul_nn (2151728003/10000000000) (586110423/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4229120137/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (446692387/1000000000) := imul_nn (4229120137/10000000000) (446692387/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (21616230623/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22180354167/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12015240717/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3152594969/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1318451/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1344973/1048576) := imul_nn (1318451/1048576) (1344973/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2601/2048) (13261/1048576) (by norm_num) hx5
  have hc5 : (22199969/78125000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (154170571/500000000) := cos_encl2 _ (2601/2048) (isub (22199969/78125000) (154170571/500000000) (imul_nn (1481192633/5000000000) (1481311093/5000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-60394617/5000000000) (60394617/5000000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2378208827/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9588533743/10000000000) := sin_encl2 _ (2601/2048) (iadd (2378208827/2500000000) (9588533743/10000000000) (imul_nn (9550302629/10000000000) (4775533211/5000000000) pt34.2 hd5.1 (by norm_num)) (imul_px (-37467321/10000000000) (37467321/10000000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1208465759/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1378944043/10000000000) := imul_nn (1208465759/10000000000) (1378944043/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (505698893/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2144062157/5000000000) := imul_nn (505698893/1250000000) (2144062157/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (11412348191/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2355929821/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16060831861/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1689850419/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp17 rp18 h1 h2
  have hx6 : (733657/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (748583/524288) := imul_nn (733657/524288) (748583/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2895/2048) (7463/524288) (by norm_num) hx6
  have hc6 : (1425003471/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (341268319/2000000000) := cos_encl2 _ (2895/2048) (isub (1425003471/10000000000) (341268319/2000000000) (imul_nn (782796609/5000000000) (195718981/1250000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-140589747/10000000000) (140589747/10000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9853372047/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2474737047/2500000000) := sin_encl2 _ (2895/2048) (iadd (9853372047/10000000000) (2474737047/2500000000) (imul_nn (9875659809/10000000000) (4938330213/5000000000) pt35.2 hd6.1 (by norm_num)) (imul_px (-11143881/5000000000) (11143881/5000000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (550076279/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (174152817/2500000000) := imul_nn (550076279/10000000000) (174152817/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3803574057/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4041230003/10000000000) := imul_nn (3803574057/10000000000) (4041230003/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (23374772661/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12127954739/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9932202959/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20939734193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-12127954739/10000000000) (-2739231171/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (15519067123/10000000000) (8343175343/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (1650228837/5000000000) (522458451/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3345785029/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (990909361/1000000000) := iadd (3345785029/5000000000) (990909361/1000000000) (iadd (52986131/156250000) (2864713001/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18261541141/10000000000) (9664463933/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10469867097/10000000000) (-4655720137/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (11410722171/5000000000) (12123690009/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3325601397/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6977350621/10000000000) := isub (3325601397/10000000000) (6977350621/10000000000) (isub (5514596283/2000000000) (29798794963/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3345785029/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3325601397/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (51/64) (856159/2097152) (3345785029/5000000000) (3325601397/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (51/64) ≤ t) (h4 : t ≤ (13/16)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (51/64) ≤ t ∧ t ≤ (13/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (144717/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (147635/262144) := imul_nn (144717/262144) (147635/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (571/1024) (1459/262144) (by norm_num) hx2
  have hc2 : (8455601311/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8514635701/10000000000) := cos_encl2 _ (571/1024) (isub (8455601311/10000000000) (8514635701/10000000000) (imul_nn (1697010559/2000000000) (8485184217/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-7362871/2500000000) (7362871/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5244350949/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5338883927/10000000000) := sin_encl2 _ (571/1024) (iadd (5244350949/10000000000) (5338883927/10000000000) (imul_nn (2645788229/5000000000) (2645829209/5000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-47225509/10000000000) (47225509/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2925446921/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (376297379/625000000) := imul_nn (2925446921/5000000000) (376297379/625000000) hp2 hc2 (by norm_num)
  have hi2 : (3628853767/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3775161919/10000000000) := imul_nn (3628853767/10000000000) (3775161919/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7925446921/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1001297379/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3628853767/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3775161919/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (458991/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (468241/524288) := imul_nn (458991/524288) (468241/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1811/2048) (4625/524288) (by norm_num) hx3
  have hc3 : (3135004527/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (640671653/1000000000) := cos_encl2 _ (1811/2048) (isub (3135004527/5000000000) (640671653/1000000000) (imul_nn (3169119739/5000000000) (3169243053/5000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-8528803/1250000000) (8528803/1250000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7678355521/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7790486221/10000000000) := sin_encl2 _ (1811/2048) (iadd (7678355521/10000000000) (7790486221/10000000000) (imul_nn (7734270397/10000000000) (1546914269/2000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-13978719/2500000000) (13978719/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (437227437/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3698920593/10000000000) := imul_nn (437227437/1250000000) (3698920593/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4283486899/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (449784063/1000000000) := imul_nn (4283486899/10000000000) (449784063/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (9674356669/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19719678657/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3956170333/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8273002549/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1158365/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1181475/1048576) := imul_nn (1158365/1048576) (1181475/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2285/2048) (11555/1048576) (by norm_num) hx4
  have hc4 : (2148017923/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1123566761/2500000000) := cos_encl2 _ (2285/2048) (isub (2148017923/5000000000) (1123566761/2500000000) (imul_nn (439501801/1000000000) (54941061/125000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-24745541/2500000000) (24745541/2500000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4466653187/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1806144251/2000000000) := sin_encl2 _ (2285/2048) (iadd (4466653187/5000000000) (1806144251/2000000000) (imul_nn (71853929/80000000) (1122785813/1250000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-48434751/10000000000) (48434751/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2056948359/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1123567029/5000000000) := imul_nn (2056948359/10000000000) (1123567029/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (534660049/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (903072341/2000000000) := imul_nn (534660049/1250000000) (903072341/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (21405661697/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4393362543/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6094810529/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6394182127/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (672229/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (685595/524288) := imul_nn (672229/524288) (685595/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (663/512) (6683/524288) (by norm_num) hx5
  have hc5 : (1300507389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2846532481/10000000000) := cos_encl2 _ (663/512) (isub (1300507389/5000000000) (2846532481/10000000000) (imul_nn (340457873/1250000000) (108955371/400000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-61324103/5000000000) (61324103/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1198296403/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2414148647/2500000000) := sin_encl2 _ (663/512) (iadd (1198296403/1250000000) (2414148647/2500000000) (imul_nn (4810546031/5000000000) (7697499/8000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-17360419/5000000000) (17360419/5000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (553076029/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (31825213/250000000) := imul_nn (553076029/5000000000) (31825213/250000000) hp5 hc5 (by norm_num)
  have hi5 : (4076864287/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2159281031/5000000000) := imul_nn (4076864287/10000000000) (2159281031/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4502362751/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4647964247/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3253297069/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4276731579/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp17 rp18 h1 h2
  have hx6 : (1497165/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1526707/1048576) := imul_nn (1497165/1048576) (1526707/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2953/2048) (14771/1048576) (by norm_num) hx6
  have hc6 : (572812589/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1425149821/10000000000) := cos_encl2 _ (2953/2048) (isub (572812589/5000000000) (1425149821/10000000000) (imul_nn (1285323729/10000000000) (128545127/1000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-139698551/10000000000) (139698551/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (494897243/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9935144403/10000000000) := sin_encl2 _ (2953/2048) (iadd (494897243/500000000) (9935144403/10000000000) (imul_nn (9916052657/10000000000) (4958518303/5000000000) pt40.2 hd6.1 (by norm_num)) (imul_px (-18107797/10000000000) (18107797/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (55278921/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (58181517/1000000000) := imul_nn (55278921/1250000000) (58181517/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3820779943/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4056007051/10000000000) := imul_nn (3820779943/10000000000) (4056007051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (22954045123/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4764327281/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2510908161/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21162933367/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp42 rp43 h1 h2
  have hx7 : (1625971/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1657997/1048576) := imul_nn (1625971/1048576) (1657997/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3207/2048) (16013/1048576) (by norm_num) hx7
  have hc7 : (-20786471/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (201493439/10000000000) := cos_encl2 _ (3207/2048) (isub (-20786471/2000000000) (201493439/10000000000) (imul_nn (48777697/10000000000) (48783387/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-38177513/2500000000) (38177513/2500000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1999593999/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1000062599/1000000000) := sin_encl2 _ (3207/2048) (iadd (1999593999/2000000000) (1000062599/1000000000) (imul_nn (312459843/312500000) (9999881009/10000000000) pt41.2 hd7.1 (by norm_num)) (imul_px (-744981/10000000000) (744981/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-39282753/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (76157391/10000000000) := imul_px (-39282753/10000000000) (76157391/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1777965331/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3779882761/10000000000) := imul_nn (1777965331/5000000000) (3779882761/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2291476237/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5974448449/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (472863919/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (194865751/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-5974448449/5000000000) (-537064743/500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4710167943/2500000000) (2533254763/1250000000) hT hI7 (by norm_num)
  have e3 := icmul (-274979271/10000000000) (533101737/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (6616795603/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (10057844981/10000000000) := iadd (6616795603/10000000000) (10057844981/10000000000) (iadd (3445887437/5000000000) (2381185811/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18260201263/10000000000) (970847873/500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-194865751/156250000) (-11082748101/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (12445757317/5000000000) (26459179327/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2883770037/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (699685089/1000000000) := isub (2883770037/10000000000) (699685089/1000000000) (isub (7335737341/2500000000) (7972091381/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6616795603/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2883770037/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (17/32) (13/16) (3170597/8388608) (6616795603/10000000000) (2883770037/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (25/32) ≤ t) (h4 : t ≤ (13/16)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25/32) ≤ t ∧ t ≤ (13/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2 : (141901/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (147635/262144) := imul_nn (141901/262144) (147635/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1131/2048) (2867/262144) (by norm_num) hx2
  have hc2 : (1691120063/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8570857887/10000000000) := cos_encl2 _ (1131/2048) (isub (1691120063/2000000000) (8570857887/10000000000) (imul_nn (8512974521/10000000000) (8513483681/10000000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-28687103/5000000000) (28687103/5000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5152584111/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2669558661/5000000000) := sin_encl2 _ (1131/2048) (iadd (5152584111/10000000000) (2669558661/5000000000) (imul_nn (1311423461/2500000000) (5246007589/10000000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-93109733/10000000000) (93109733/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1145104069/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5930648737/10000000000) := imul_nn (1145104069/2000000000) (5930648737/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3488956911/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (738885881/2000000000) := imul_nn (3488956911/10000000000) (738885881/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3145104069/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15930648737/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3488956911/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (738885881/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (899983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (936049/1048576) := imul_nn (899983/1048576) (936049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1793/2048) (18033/1048576) (by norm_num) hx3
  have hc3 : (78415247/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1634568247/2500000000) := cos_encl2 _ (1793/2048) (isub (78415247/125000000) (1634568247/2500000000) (imul_nn (6405272701/10000000000) (6406220047/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-132052941/10000000000) (132052941/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (945907101/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7788735643/10000000000) := sin_encl2 _ (1793/2048) (iadd (945907101/1250000000) (7788735643/10000000000) (imul_nn (1919357119/2500000000) (307142559/400000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-27542917/2500000000) (27542917/2500000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (211343897/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3647476543/10000000000) := imul_nn (211343897/625000000) (3647476543/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4079037189/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1086266611/2500000000) := imul_nn (4079037189/10000000000) (1086266611/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19107022697/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (122363283/62500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (75679941/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8039495849/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp26 rp27 h1 h2
  have hx4 : (1135209/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1181079/1048576) := imul_nn (1135209/1048576) (1181079/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1131/1024) (22935/1048576) (by norm_num) hx4
  have hc4 : (2149716109/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (586406763/1250000000) := cos_encl2 _ (1131/1024) (isub (2149716109/5000000000) (586406763/1250000000) (imul_nn (898961089/2000000000) (4495880877/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-195373227/10000000000) (195373227/10000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4415943549/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4515348123/5000000000) := sin_encl2 _ (1131/1024) (iadd (4415943549/5000000000) (4515348123/5000000000) (imul_nn (1786044669/2000000000) (8932359999/10000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-98336247/10000000000) (98336247/10000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (394259547/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (140386303/625000000) := imul_nn (394259547/2000000000) (140386303/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4049436797/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (8647827/20000000) := imul_nn (4049436797/10000000000) (8647827/20000000) hp4 hs4 (by norm_num)
  have hS4 : (1317395027/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1364019133/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11617430897/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12363409349/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp29 rp30 h1 h2
  have hx5 : (1318451/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1371597/1048576) := imul_nn (1318451/1048576) (1371597/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2627/2048) (26573/1048576) (by norm_num) hx5
  have hc5 : (324655499/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1542054777/5000000000) := cos_encl2 _ (2627/2048) (isub (324655499/1250000000) (1542054777/5000000000) (imul_nn (2840220617/10000000000) (2841132929/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-1943813/80000000) (1943813/80000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4756414223/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1931981423/2000000000) := sin_encl2 _ (2627/2048) (iadd (4756414223/5000000000) (1931981423/2000000000) (imul_nn (4792414201/5000000000) (9587907159/10000000000) pt47.2 hd5.1 (by norm_num)) (imul_px (-17999989/2500000000) (17999989/2500000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (525184551/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (131160213/1000000000) := imul_nn (525184551/5000000000) (131160213/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (1923573817/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2054070149/5000000000) := imul_nn (1923573817/5000000000) (2054070149/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (11064344767/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11567954129/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15464578531/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16471549647/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6 : (733827/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (763261/524288) := imul_nn (733827/524288) (763261/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (731/512) (14717/524288) (by norm_num) hx6
  have hc6 : (573672971/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1703581339/10000000000) := cos_encl2 _ (731/512) (isub (573672971/5000000000) (1703581339/10000000000) (imul_nn (712591393/5000000000) (285148899/2000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-69459211/2500000000) (69459211/2500000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9853920013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9937862097/10000000000) := sin_encl2 _ (731/512) (iadd (9853920013/10000000000) (9937862097/10000000000) (imul_nn (9893941303/10000000000) (9897840807/10000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-4002129/1000000000) (4002129/1000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (41877827/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (8220159/125000000) := imul_nn (41877827/1000000000) (8220159/125000000) hp6 hc6 (by norm_num)
  have hi6 : (719331011/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1918095829/5000000000) := imul_nn (719331011/2000000000) (1918095829/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5636866951/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (11896760489/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9530616793/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4061548261/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-11153212959/10000000000) (-2466129291/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (14891588739/10000000000) (16500039811/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (125633481/500000000) (24660477/62500000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (31255227/50000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (10581198967/10000000000) := iadd (31255227/50000000) (10581198967/10000000000) (iadd (186918789/500000000) (6635522647/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17615209221/10000000000) (3866447159/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9519253737/10000000000) (-8339289693/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (2157993033/1000000000) (5754287487/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1468674483/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3635779601/5000000000) := isub (1468674483/5000000000) (3635779601/5000000000) (isub (12977249457/5000000000) (7212872383/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (31255227/50000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1468674483/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (13/16) (404769/1048576) (31255227/50000000) (1468674483/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/4) ≤ t) (h4 : t ≤ (25/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (25/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (545113/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (567975/1048576) := imul_nn (545113/1048576) (567975/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1087/2048) (11431/1048576) (by norm_num) hx2
  have hc2 : (85685229/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4339699781/5000000000) := cos_encl2 _ (1087/2048) (isub (85685229/100000000) (4339699781/5000000000) (imul_nn (8623705001/10000000000) (8624217461/10000000000) pt19.1 hd2.1 (by norm_num)) (imul_px (-55182101/10000000000) (55182101/10000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4967586839/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1031184119/2000000000) := sin_encl2 _ (1087/2048) (iadd (4967586839/10000000000) (1031184119/2000000000) (imul_nn (202464133/400000000) (5061904109/10000000000) pt19.2 hd2.1 (by norm_num)) (imul_px (-47008243/5000000000) (47008243/5000000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (111119967/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (293853179/500000000) := imul_nn (111119967/200000000) (293853179/500000000) hp2 hc2 (by norm_num)
  have hi2 : (3221080763/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1745608837/5000000000) := imul_nn (3221080763/10000000000) (1745608837/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (311119967/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (793853179/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3221080763/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1745608837/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (900369/1048576) := imul_nn (863983/1048576) (900369/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1723/2048) (18193/1048576) (by norm_num) hx3
  have hc3 : (130690531/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6794226673/10000000000) := cos_encl2 _ (1723/2048) (isub (130690531/200000000) (6794226673/10000000000) (imul_nn (666387503/1000000000) (6664878193/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-202107/15625000) (202107/15625000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3669200069/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1892699037/2500000000) := sin_encl2 _ (1723/2048) (iadd (3669200069/5000000000) (1892699037/2500000000) (imul_nn (7454037087/10000000000) (7455159199/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-115636949/10000000000) (115636949/10000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1644308091/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (183117339/500000000) := imul_nn (1644308091/5000000000) (183117339/500000000) hp3 hc3 (by norm_num)
  have hi3 : (3693179799/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (816189457/2000000000) := imul_nn (3693179799/10000000000) (816189457/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4711153633/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (488485259/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3457130281/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7572164959/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (567975/524288) := imul_nn (545113/524288) (567975/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1087/1024) (11431/524288) (by norm_num) hx4
  have hc4 : (4683905579/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2532893167/5000000000) := cos_encl2 _ (1087/1024) (isub (4683905579/10000000000) (2532893167/5000000000) (imul_nn (609283319/1250000000) (4875425361/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-190360973/10000000000) (190360973/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2155654681/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4418645391/5000000000) := sin_encl2 _ (1087/1024) (iadd (2155654681/2500000000) (4418645391/5000000000) (imul_nn (8728917147/10000000000) (8730992359/10000000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-106298423/10000000000) (106298423/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (492334759/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (464534809/2000000000) := imul_nn (492334759/2500000000) (464534809/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (906340839/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4051917031/10000000000) := imul_nn (906340839/2500000000) (4051917031/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (650436049/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4372416881/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5269811959/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1162408199/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1265713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1318863/1048576) := imul_nn (1265713/1048576) (1318863/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (631/512) (26575/1048576) (by norm_num) hx5
  have hc5 : (3079407671/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3558609417/10000000000) := cos_encl2 _ (631/512) (isub (3079407671/10000000000) (3558609417/10000000000) (imul_nn (3318475497/10000000000) (3319541591/10000000000) pt28.1 hd5.1 (by norm_num)) (imul_px (-119533913/5000000000) (119533913/5000000000) pt28.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9345795621/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1903417061/2000000000) := sin_encl2 _ (631/512) (iadd (9345795621/10000000000) (1903417061/2000000000) (imul_nn (1885985147/2000000000) (9432955191/10000000000) pt28.2 hd5.1 (by norm_num)) (imul_px (-42065057/5000000000) (42065057/5000000000) pt28.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (563093839/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (359790623/2500000000) := imul_nn (563093839/5000000000) (359790623/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (427238003/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3848872017/10000000000) := imul_nn (427238003/1250000000) (3848872017/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (10970070623/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23301246897/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6978763971/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15472954007/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (704303/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (733905/524288) := imul_nn (704303/524288) (733905/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2809/2048) (14801/524288) (by norm_num) hx6
  have hc6 : (1701480353/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8811389/39062500) := cos_encl2 _ (2809/2048) (isub (1701480353/10000000000) (8811389/39062500) (imul_nn (494550917/2500000000) (1978992269/10000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-55344663/2000000000) (55344663/2000000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (608903087/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9858091979/10000000000) := sin_encl2 _ (2809/2048) (iadd (608903087/625000000) (9858091979/10000000000) (imul_nn (306197427/312500000) (9802223707/10000000000) pt59.2 hd6.1 (by norm_num)) (imul_px (-3491767/625000000) (3491767/625000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (277620931/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (823330967/10000000000) := imul_nn (277620931/5000000000) (823330967/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1589620397/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3598180751/10000000000) := imul_nn (1589620397/5000000000) (3598180751/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (5623845777/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3015572233/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (535524023/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9535567379/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-329828213/312500000) (-1687153733/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1606572069/1250000000) (1489932403/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (832862793/2500000000) (2469992901/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1407381227/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (11403541167/10000000000) := iadd (1407381227/2500000000) (11403541167/10000000000) (iadd (287259217/1250000000) (1292711073/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16871537331/10000000000) (18847326457/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-8343621457/10000000000) (-1606572069/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (4768861191/2500000000) (10794542253/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1708741101/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (162310063/200000000) := isub (1708741101/10000000000) (162310063/200000000) (isub (23297825607/10000000000) (13595473957/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1407381227/2500000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1708741101/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (5/8) (25/32) (6123645/16777216) (1407381227/2500000000) (1708741101/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (25/32) ≤ t) (h4 : t ≤ (13/16)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25/32) ≤ t ∧ t ≤ (13/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2 : (141901/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (147635/262144) := imul_nn (141901/262144) (147635/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1131/2048) (2867/262144) (by norm_num) hx2
  have hc2 : (1691120063/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8570857887/10000000000) := cos_encl2 _ (1131/2048) (isub (1691120063/2000000000) (8570857887/10000000000) (imul_nn (8512974521/10000000000) (8513483681/10000000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-28687103/5000000000) (28687103/5000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5152584111/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2669558661/5000000000) := sin_encl2 _ (1131/2048) (iadd (5152584111/10000000000) (2669558661/5000000000) (imul_nn (1311423461/2500000000) (5246007589/10000000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-93109733/10000000000) (93109733/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5482777131/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5803566983/10000000000) := imul_nn (5482777131/10000000000) (5803566983/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (208814789/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3615265289/10000000000) := imul_nn (208814789/625000000) (3615265289/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15482777131/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15803566983/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (208814789/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3615265289/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp53 rp54 h1 h2
  have hx3 : (899983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (936049/1048576) := imul_nn (899983/1048576) (936049/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1793/2048) (18033/1048576) (by norm_num) hx3
  have hc3 : (78415247/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1634568247/2500000000) := cos_encl2 _ (1793/2048) (isub (78415247/125000000) (1634568247/2500000000) (imul_nn (6405272701/10000000000) (6406220047/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-132052941/10000000000) (132052941/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (945907101/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7788735643/10000000000) := sin_encl2 _ (1793/2048) (iadd (945907101/1250000000) (7788735643/10000000000) (imul_nn (1919357119/2500000000) (307142559/400000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-27542917/2500000000) (27542917/2500000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1578554457/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3524378001/10000000000) := imul_nn (1578554457/5000000000) (3524378001/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (380835597/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (524803121/1250000000) := imul_nn (380835597/1000000000) (524803121/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3727977209/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2415993123/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3574696297/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7813690257/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4 : (1135209/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1181079/1048576) := imul_nn (1135209/1048576) (1181079/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1131/1024) (22935/1048576) (by norm_num) hx4
  have hc4 : (2149716109/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (586406763/1250000000) := cos_encl2 _ (1131/1024) (isub (2149716109/5000000000) (586406763/1250000000) (imul_nn (898961089/2000000000) (4495880877/10000000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-195373227/10000000000) (195373227/10000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4415943549/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4515348123/5000000000) := sin_encl2 _ (1131/1024) (iadd (4415943549/5000000000) (4515348123/5000000000) (imul_nn (1786044669/2000000000) (8932359999/10000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-98336247/10000000000) (98336247/10000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (361537591/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2150950203/10000000000) := imul_nn (361537591/2000000000) (2150950203/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1856674919/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4140593857/10000000000) := imul_nn (1856674919/5000000000) (4140593857/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10223787/5000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21478895187/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (339460701/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5977142057/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1318451/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1371597/1048576) := imul_nn (1318451/1048576) (1371597/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2627/2048) (26573/1048576) (by norm_num) hx5
  have hc5 : (324655499/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1542054777/5000000000) := cos_encl2 _ (2627/2048) (isub (324655499/1250000000) (1542054777/5000000000) (imul_nn (2840220617/10000000000) (2841132929/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-1943813/80000000) (1943813/80000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4756414223/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1931981423/2000000000) := sin_encl2 _ (2627/2048) (iadd (4756414223/5000000000) (1931981423/2000000000) (imul_nn (4792414201/5000000000) (9587907159/10000000000) pt47.2 hd5.1 (by norm_num)) (imul_px (-17999989/2500000000) (17999989/2500000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (949852859/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (249453327/2000000000) := imul_nn (949852859/10000000000) (249453327/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3478990547/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3906631599/10000000000) := imul_nn (3478990547/10000000000) (3906631599/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (21397426859/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11363080911/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14341732979/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15860915713/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (733827/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (763261/524288) := imul_nn (733827/524288) (763261/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (731/512) (14717/524288) (by norm_num) hx6
  have hc6 : (573672971/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1703581339/10000000000) := cos_encl2 _ (731/512) (isub (573672971/5000000000) (1703581339/10000000000) (imul_nn (712591393/5000000000) (285148899/2000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-69459211/2500000000) (69459211/2500000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9853920013/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9937862097/10000000000) := sin_encl2 _ (731/512) (iadd (9853920013/10000000000) (9937862097/10000000000) (imul_nn (9893941303/10000000000) (9897840807/10000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-4002129/1000000000) (4002129/1000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (374411903/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (124360649/2000000000) := imul_nn (374411903/10000000000) (124360649/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (401952107/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3627296659/10000000000) := imul_nn (401952107/1250000000) (3627296659/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (10885919381/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (23347965067/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3511469967/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4872053093/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (1594089/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1658135/1048576) := imul_nn (1594089/1048576) (1658135/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (397/256) (32023/1048576) (by norm_num) hx7
  have hc7 : (-21057977/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (505471363/10000000000) := cos_encl2 _ (397/256) (isub (-21057977/2000000000) (505471363/10000000000) (imul_nn (200044073/10000000000) (40027481/2000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-152666979/5000000000) (152666979/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (399488903/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (200082183/200000000) := sin_encl2 _ (397/256) (iadd (399488903/400000000) (200082183/200000000) (imul_nn (4996667337/5000000000) (9997997051/10000000000) pt62.2 hd7.1 (by norm_num)) (imul_px (-6112099/10000000000) (6112099/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-35238647/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (169172251/10000000000) := imul_px (-35238647/10000000000) (169172251/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (295977177/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (133927877/400000000) := imul_nn (295977177/1000000000) (133927877/400000000) hp7 hs7 (by norm_num)
  have hS7 : (4347320023/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (11758568659/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4103424321/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (22836409297/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-10288747577/10000000000) (-8151225043/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (16029001253/10000000000) (9277291277/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-246670529/10000000000) (1184205757/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (5493583147/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (2896890817/2500000000) := iadd (5493583147/10000000000) (2896890817/2500000000) (iadd (1435063419/2500000000) (10403357511/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16981718839/10000000000) (19107674071/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-2497732267/2500000000) (-7693920601/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (2071840239/1000000000) (937495139/400000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (247652193/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (8380200749/10000000000) := isub (247652193/2000000000) (8380200749/10000000000) (isub (308445493/125000000) (29098603139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5493583147/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (247652193/2000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (5/8) (13/16) (5615035/16777216) (5493583147/10000000000) (247652193/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/4) ≤ t) (h4 : t ≤ (13/16)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (25/32) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (49/64) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (51/64) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (25/32) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      exact bx7 σ t g1 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (3/4) ≤ |s.im| → |s.im| ≤ (13/16) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c12
end EM

#print axioms EM.RB_T100_c12.zeta_ne_zero_rect
