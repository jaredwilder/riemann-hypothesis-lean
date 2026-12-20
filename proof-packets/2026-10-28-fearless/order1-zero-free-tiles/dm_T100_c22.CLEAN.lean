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

namespace RB_T100_c22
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

theorem pt0 : ((1562267889/2000000000) ≤ Real.cos (1381/2048) ∧ Real.cos (1381/2048) ≤ (3905669723/5000000000)) ∧ ((6243634843/10000000000) ≤ Real.sin (1381/2048) ∧ Real.sin (1381/2048) ≤ (1560908711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((37622089/78125000) ≤ Real.cos (547/512) ∧ Real.cos (547/512) ≤ (4815627393/10000000000)) ∧ ((4382058101/5000000000) ≤ Real.sin (547/512) ∧ Real.sin (547/512) ≤ (8764116203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((552041833/2500000000) ≤ Real.cos (2761/2048) ∧ Real.cos (2761/2048) ≤ (2208167333/10000000000)) ∧ ((304786037/312500000) ≤ Real.sin (2761/2048) ∧ Real.sin (2761/2048) ≤ (1950630637/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((10733227/2000000000) ≤ Real.cos (1603/1024) ∧ Real.cos (1603/1024) ≤ (6708267/1250000000)) ∧ ((2499963999/2500000000) ≤ Real.sin (1603/1024) ∧ Real.sin (1603/1024) ≤ (9999855997/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1710344109/10000000000) ≤ Real.cos (3569/2048) ∧ Real.cos (3569/2048) ≤ (-427586027/2500000000)) ∧ ((4926325279/5000000000) ≤ Real.sin (3569/2048) ∧ Real.sin (3569/2048) ≤ (9852650559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-197660879/625000000) ≤ Real.cos (969/512) ∧ Real.cos (969/512) ≤ (-3162574063/10000000000)) ∧ ((4743367087/5000000000) ≤ Real.sin (969/512) ∧ Real.sin (969/512) ≤ (379469367/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4364638247/10000000000) ≤ Real.cos (2071/1024) ∧ Real.cos (2071/1024) ≤ (-2182319123/5000000000)) ∧ ((2249304517/2500000000) ≤ Real.sin (2071/1024) ∧ Real.sin (2071/1024) ≤ (8997218069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3888845893/5000000000) ≤ Real.cos (87/128) ∧ Real.cos (87/128) ≤ (7777691787/10000000000)) ∧ ((3142750009/5000000000) ≤ Real.sin (87/128) ∧ Real.sin (87/128) ≤ (6285500019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((2369207011/5000000000) ≤ Real.cos (1103/1024) ∧ Real.cos (1103/1024) ≤ (4738414023/10000000000)) ∧ ((4403051003/5000000000) ≤ Real.sin (1103/1024) ∧ Real.sin (1103/1024) ≤ (8806102007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((2098497903/10000000000) ≤ Real.cos (87/64) ∧ Real.cos (87/64) ≤ (131156119/625000000)) ∧ ((2444334093/2500000000) ≤ Real.sin (87/64) ∧ Real.sin (87/64) ≤ (9777336373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-73286077/10000000000) ≤ Real.cos (101/64) ∧ Real.cos (101/64) ≤ (-18321519/2500000000)) ∧ ((9999731453/10000000000) ≤ Real.sin (101/64) ∧ Real.sin (101/64) ≤ (4999865727/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-36993661/200000000) ≤ Real.cos (1799/1024) ∧ Real.cos (1799/1024) ≤ (-1849683049/10000000000)) ∧ ((9827444867/10000000000) ≤ Real.sin (1799/1024) ∧ Real.sin (1799/1024) ≤ (2456861217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-330580431/1000000000) ≤ Real.cos (3907/2048) ∧ Real.cos (3907/2048) ≤ (-3305804309/10000000000)) ∧ ((9437778227/10000000000) ≤ Real.sin (3907/2048) ∧ Real.sin (3907/2048) ≤ (2359444557/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-902679561/2000000000) ≤ Real.cos (261/128) ∧ Real.cos (261/128) ≤ (-1128349451/2500000000)) ∧ ((446176087/500000000) ≤ Real.sin (261/128) ∧ Real.sin (261/128) ≤ (8923521741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (31/32) ≤ t) (h4 : t ≤ (125/128)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (125/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (88013/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88755/131072) := imul_nn (88013/131072) (88755/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1381/2048) (371/131072) (by norm_num) hx2
  have hc2 : (7793635511/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (978626511/1250000000) := cos_encl2 _ (1381/2048) (isub (7793635511/10000000000) (978626511/1250000000) (imul_nn (7811308153/10000000000) (3905669723/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8836321/5000000000) (8836321/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (388843737/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6265744883/10000000000) := sin_encl2 _ (1381/2048) (iadd (388843737/625000000) (6265744883/10000000000) (imul_nn (6243609831/10000000000) (1560908711/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22110039/10000000000) (22110039/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5481169083/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5535948843/10000000000) := imul_nn (5481169083/10000000000) (5535948843/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4375505149/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4430551741/10000000000) := imul_nn (4375505149/10000000000) (4430551741/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15481169083/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15535948843/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4375505149/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4430551741/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1115533/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1124979/1048576) := imul_nn (1115533/1048576) (1124979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (547/512) (4723/1048576) (by norm_num) hx3
  have hc3 : (597012897/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4855102759/10000000000) := cos_encl2 _ (547/512) (isub (597012897/1250000000) (4855102759/10000000000) (imul_nn (2407789271/5000000000) (4815627393/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-19737683/5000000000) (19737683/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8742336731/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8785806771/10000000000) := sin_encl2 _ (547/512) (iadd (8742336731/10000000000) (8785806771/10000000000) (imul_nn (8764027299/10000000000) (8764116203/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2711321/1250000000) (2711321/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2733917911/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2803095703/10000000000) := imul_nn (2733917911/10000000000) (2803095703/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5004253487/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1014497877/2000000000) := imul_nn (5004253487/10000000000) (1014497877/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (9107543497/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9169522273/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2344939659/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4751520563/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (703849/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (709783/524288) := imul_nn (703849/524288) (709783/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2761/2048) (2967/524288) (by norm_num) hx4
  have hc4 : (215293787/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (565840359/2500000000) := cos_encl2 _ (2761/2048) (isub (215293787/1000000000) (565840359/2500000000) (imul_nn (2208131973/10000000000) (2208167333/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-55194103/10000000000) (55194103/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9740500761/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9765649433/10000000000) := sin_encl2 _ (2761/2048) (iadd (9740500761/10000000000) (9765649433/10000000000) (imul_nn (9752997009/10000000000) (1950630637/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562031/1250000000) (1562031/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (212974593/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (282920247/2500000000) := imul_nn (212974593/2000000000) (282920247/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4817786931/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4882825881/10000000000) := imul_nn (4817786931/10000000000) (4882825881/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19279959959/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9735362767/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14197545567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14385867007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1648065/1048576) := imul_nn (1634879/1048576) (1648065/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1603/1024) (6593/1048576) (by norm_num) hx5
  have hc5 : (-9209769/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116540979/10000000000) := cos_encl2 _ (1603/1024) (isub (-9209769/10000000000) (116540979/10000000000) (imul_nn (26832537/5000000000) (6708267/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62874843/10000000000) (62874843/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (99993209/100000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000193427/10000000000) := sin_encl2 _ (1603/1024) (iadd (99993209/100000000) (10000193427/10000000000) (imul_nn (999965833/1000000000) (9999855997/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-33743/1000000000) (33743/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-257421/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (52118731/10000000000) := imul_px (-257421/625000000) (52118731/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2207977723/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4472224193/10000000000) := imul_nn (2207977723/5000000000) (4472224193/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19275841223/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3904568853/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18613501013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11786307/6250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (909947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (917381/524288) := imul_nn (909947/524288) (917381/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3569/2048) (3717/524288) (by norm_num) hx6
  have hc6 : (-1780195607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-820224813/5000000000) := cos_encl2 _ (3569/2048) (isub (-1780195607/10000000000) (-820224813/5000000000) (imul_py (-1710344109/10000000000) (-427575281/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-34925749/5000000000) (34925749/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1968055453/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9864776241/10000000000) := sin_encl2 _ (3569/2048) (iadd (1968055453/2000000000) (9864776241/10000000000) (imul_nn (9852402947/10000000000) (9852650559/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6062841/5000000000) (6062841/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-181690513/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-660401101/10000000000) := imul_px (-181690513/2500000000) (-660401101/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3961432181/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4027279359/10000000000) := imul_nn (3961432181/10000000000) (4027279359/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (18549079171/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4715610791/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11287466597/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22885370559/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (494103/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (498153/262144) := imul_nn (494103/262144) (498153/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (969/512) (2025/262144) (by norm_num) hx7
  have hc7 : (-808964207/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-154459847/500000000) := cos_encl2 _ (969/512) (isub (-808964207/2500000000) (-154459847/500000000) (imul_py (-197660879/625000000) (-395309963/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18320691/2500000000) (18320691/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2365505249/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9511164307/10000000000) := sin_encl2 _ (969/512) (iadd (2365505249/2500000000) (9511164307/10000000000) (imul_nn (1185806391/1250000000) (379469367/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6107533/2500000000) (6107533/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1223039383/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-574995041/5000000000) := imul_px (-1223039383/10000000000) (-574995041/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3522349177/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (898720891/2500000000) := imul_nn (3522349177/10000000000) (898720891/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (4331509947/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8856226541/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26097282371/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26480254123/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2112059/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2129349/1048576) := imul_nn (2112059/1048576) (2129349/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2071/1024) (8645/1048576) (by norm_num) hx8
  have hc8 : (-2219407971/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2145156107/5000000000) := cos_encl2 _ (2071/1024) (isub (-2219407971/5000000000) (-2145156107/5000000000) (imul_py (-4364638247/10000000000) (-4364489909/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-14835539/2000000000) (14835539/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2240231991/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9033202393/10000000000) := sin_encl2 _ (2071/1024) (iadd (2240231991/2500000000) (9033202393/10000000000) (imul_nn (281153509/312500000) (8997218069/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-8996081/2500000000) (8996081/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-784679531/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-746205263/5000000000) := imul_px (-784679531/5000000000) (-746205263/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (311711189/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1596860313/5000000000) := imul_nn (311711189/1000000000) (1596860313/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7878340363/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (4055010639/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29214394261/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29673974749/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-4055010639/5000000000) (-3877620647/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (707536111/250000000) (14489245483/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-784679531/625000000) (-746205263/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3818275333/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1160495683/1250000000) := iadd (3818275333/5000000000) (1160495683/1250000000) (iadd (10095711581/5000000000) (2652906209/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15264284453/10000000000) (15839885309/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-118695899/80000000) (-575158387/400000000) hM hI8 (by norm_num)
  have f3 := icmul (311711189/125000000) (1596860313/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (51168489/125000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1434994391/2500000000) := isub (51168489/125000000) (1434994391/2500000000) (isub (926351379/312500000) (7669218171/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3818275333/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (51168489/125000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (65/128) (125/128) (1482911/4194304) (3818275333/5000000000) (51168489/125000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (31/32) ≤ t) (h4 : t ≤ (125/128)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (125/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (88013/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88755/131072) := imul_nn (88013/131072) (88755/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1381/2048) (371/131072) (by norm_num) hx2
  have hc2 : (7793635511/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (978626511/1250000000) := cos_encl2 _ (1381/2048) (isub (7793635511/10000000000) (978626511/1250000000) (imul_nn (7811308153/10000000000) (3905669723/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8836321/5000000000) (8836321/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (388843737/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6265744883/10000000000) := sin_encl2 _ (1381/2048) (iadd (388843737/625000000) (6265744883/10000000000) (imul_nn (6243609831/10000000000) (1560908711/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22110039/10000000000) (22110039/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (681445983/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2753025667/5000000000) := imul_nn (681445983/1250000000) (2753025667/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2175937551/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1101656013/2500000000) := imul_nn (2175937551/5000000000) (1101656013/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1931445983/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7753025667/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2175937551/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1101656013/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (1115533/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1124979/1048576) := imul_nn (1115533/1048576) (1124979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (547/512) (4723/1048576) (by norm_num) hx3
  have hc3 : (597012897/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4855102759/10000000000) := cos_encl2 _ (547/512) (isub (597012897/1250000000) (4855102759/10000000000) (imul_nn (2407789271/5000000000) (4815627393/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-19737683/5000000000) (19737683/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8742336731/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8785806771/10000000000) := sin_encl2 _ (547/512) (iadd (8742336731/10000000000) (8785806771/10000000000) (imul_nn (8764027299/10000000000) (8764116203/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2711321/1250000000) (2711321/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1355276627/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (555827997/2000000000) := imul_nn (1355276627/5000000000) (555827997/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4961486049/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2514569527/5000000000) := imul_nn (4961486049/10000000000) (2514569527/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9081060559/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18285191319/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9313361151/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4717881553/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (703849/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (709783/524288) := imul_nn (703849/524288) (709783/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2761/2048) (2967/524288) (by norm_num) hx4
  have hc4 : (215293787/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (565840359/2500000000) := cos_encl2 _ (2761/2048) (isub (215293787/1000000000) (565840359/2500000000) (imul_nn (2208131973/10000000000) (2208167333/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-55194103/10000000000) (55194103/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9740500761/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9765649433/10000000000) := sin_encl2 _ (2761/2048) (iadd (9740500761/10000000000) (9765649433/10000000000) (imul_nn (9752997009/10000000000) (1950630637/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562031/1250000000) (1562031/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1053402113/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (111949067/1000000000) := imul_nn (1053402113/10000000000) (111949067/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4765889547/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (193209149/400000000) := imul_nn (4765889547/10000000000) (193209149/400000000) hp4 hs4 (by norm_num)
  have hS4 : (19215523231/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19404681989/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7039625349/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14265991831/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1648065/1048576) := imul_nn (1634879/1048576) (1648065/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1603/1024) (6593/1048576) (by norm_num) hx5
  have hc5 : (-9209769/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116540979/10000000000) := cos_encl2 _ (1603/1024) (isub (-9209769/10000000000) (116540979/10000000000) (imul_nn (26832537/5000000000) (6708267/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62874843/10000000000) (62874843/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (99993209/100000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000193427/10000000000) := sin_encl2 _ (1603/1024) (iadd (99993209/100000000) (10000193427/10000000000) (imul_nn (999965833/1000000000) (9999855997/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-33743/1000000000) (33743/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-508409/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (51467507/10000000000) := imul_px (-508409/1250000000) (51467507/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (436077781/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2208171879/5000000000) := imul_nn (436077781/1000000000) (2208171879/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (19211455959/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2432018687/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4610007127/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18682335589/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6 : (909947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (917381/524288) := imul_nn (909947/524288) (917381/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3569/2048) (3717/524288) (by norm_num) hx6
  have hc6 : (-1780195607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-820224813/5000000000) := cos_encl2 _ (3569/2048) (isub (-1780195607/10000000000) (-820224813/5000000000) (imul_py (-1710344109/10000000000) (-427575281/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-34925749/5000000000) (34925749/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1968055453/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9864776241/10000000000) := sin_encl2 _ (3569/2048) (iadd (1968055453/2000000000) (9864776241/10000000000) (imul_nn (9852402947/10000000000) (9852650559/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6062841/5000000000) (6062841/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-716659623/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-325610587/5000000000) := imul_px (-716659623/10000000000) (-325610587/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1953183083/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1985648877/5000000000) := imul_nn (1953183083/5000000000) (1985648877/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1155924771/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9402464161/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11173197337/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22653633343/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7 : (494103/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (498153/262144) := imul_nn (494103/262144) (498153/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (969/512) (2025/262144) (by norm_num) hx7
  have hc7 : (-808964207/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-154459847/500000000) := cos_encl2 _ (969/512) (isub (-808964207/2500000000) (-154459847/500000000) (imul_py (-197660879/625000000) (-395309963/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18320691/2500000000) (18320691/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2365505249/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9511164307/10000000000) := sin_encl2 _ (969/512) (iadd (2365505249/2500000000) (9511164307/10000000000) (imul_nn (1185806391/1250000000) (379469367/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6107533/2500000000) (6107533/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-301146731/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-22652793/200000000) := imul_px (-301146731/2500000000) (-22652793/200000000) hp7 hc7 (by norm_num)
  have hi7 : (867301467/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3540646191/10000000000) := imul_nn (867301467/2500000000) (3540646191/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4322552353/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (552259021/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12907800271/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13097139767/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8698079581/10000000000) (-8374945183/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (1000354521/400000000) (6395087777/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-2108027117/2500000000) (-158569551/200000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (246208593/312500000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (74215427/80000000) := iadd (246208593/312500000) (74215427/80000000) (iadd (4077695861/2500000000) (688216237/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16749890367/10000000000) (17258094407/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12892496959/10000000000) (-1563053939/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (6071110269/2500000000) (24784523337/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2234899271/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (586615029/1000000000) := isub (2234899271/5000000000) (586615029/1000000000) (isub (29254321879/10000000000) (15075295683/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (246208593/312500000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2234899271/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (65/128) (33/64) (125/128) (3122761/8388608) (246208593/312500000) (2234899271/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (125/128) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (125/128) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (354891/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (357813/524288) := imul_nn (354891/524288) (357813/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (87/128) (1461/524288) (by norm_num) hx2
  have hc2 : (970018273/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (779520719/1000000000) := cos_encl2 _ (87/128) (isub (970018273/1250000000) (779520719/1000000000) (imul_nn (7777661587/10000000000) (7777691787/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-17515403/10000000000) (17515403/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3131901007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3153586809/5000000000) := sin_encl2 _ (87/128) (iadd (3131901007/5000000000) (3153586809/5000000000) (imul_nn (6285475613/10000000000) (6285500019/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-21673599/10000000000) (21673599/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2728808223/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1102409033/2000000000) := imul_nn (2728808223/5000000000) (1102409033/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4405255787/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4459846287/10000000000) := imul_nn (4405255787/10000000000) (4459846287/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7728808223/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3102409033/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4405255787/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4459846287/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1124965/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1124965/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1103/1024) (4507/1048576) (by norm_num) hx3
  have hc3 : (2350259887/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9552529/20000000) := cos_encl2 _ (1103/1024) (isub (2350259887/5000000000) (9552529/20000000) (imul_nn (4738370251/10000000000) (4738414023/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-37850477/10000000000) (37850477/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8785653961/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8826468707/10000000000) := sin_encl2 _ (1103/1024) (iadd (8785653961/10000000000) (8826468707/10000000000) (imul_nn (8806020661/10000000000) (8806102007/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-203667/100000000) (203667/100000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1345326381/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3446973/12500000) := imul_nn (1345326381/5000000000) (3446973/12500000) hp3 hc3 (by norm_num)
  have hi3 : (5029048963/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5095965571/10000000000) := imul_nn (5029048963/10000000000) (5095965571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2268533651/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3653924713/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (37737219/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4777905929/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1419565/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1431251/1048576) := imul_nn (1419565/1048576) (1431251/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (87/64) (5843/1048576) (by norm_num) hx4
  have hc4 : (408796577/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1076490171/5000000000) := cos_encl2 _ (87/64) (isub (408796577/2000000000) (1076490171/5000000000) (imul_nn (2098465323/10000000000) (131156119/625000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-27241219/5000000000) (27241219/5000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (390619643/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9789029873/10000000000) := sin_encl2 _ (87/64) (iadd (390619643/400000000) (9789029873/10000000000) (imul_nn (391087383/400000000) (9777336373/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-23387/20000000) (23387/20000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1010982317/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (269122607/2500000000) := imul_nn (1010982317/10000000000) (269122607/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (150942109/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (611814513/1250000000) := imul_nn (150942109/312500000) (611814513/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (766370061/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19346113993/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7132226119/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7225163981/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (25751/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25961/16384) := imul_nn (25751/16384) (25961/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (101/64) (105/16384) (by norm_num) hx5
  have hc5 : (-137371271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9199377/10000000000) := cos_encl2 _ (101/64) (isub (-137371271/10000000000) (-9199377/10000000000) (imul_py (-73286077/10000000000) (-73284571/10000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-32042597/5000000000) (32042597/5000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9999056433/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5000100561/5000000000) := sin_encl2 _ (101/64) (iadd (9999056433/10000000000) (5000100561/5000000000) (imul_nn (9999526101/10000000000) (4999865727/5000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-117417/2500000000) (117417/2500000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-15358581/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4062679/10000000000) := imul_px (-15358581/2500000000) (-4062679/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4415838651/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (894445527/2000000000) := imul_nn (4415838651/10000000000) (894445527/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (19097817201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9671025657/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18680290889/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18922555597/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1834761/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1849591/1048576) := imul_nn (1834761/1048576) (1849591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1799/1024) (7415/1048576) (by norm_num) hx6
  have hc6 : (-959588889/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1780142073/10000000000) := cos_encl2 _ (1799/1024) (isub (-959588889/5000000000) (-1780142073/10000000000) (imul_py (-36993661/200000000) (-1849636801/10000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-8686841/1250000000) (8686841/1250000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4907059563/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9840524893/10000000000) := sin_encl2 _ (1799/1024) (iadd (4907059563/5000000000) (9840524893/10000000000) (imul_nn (9827199151/10000000000) (2456861217/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-523201/400000000) (523201/400000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-156700261/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-35831877/500000000) := imul_px (-156700261/2000000000) (-35831877/500000000) hp6 hc6 (by norm_num)
  have hi6 : (790180323/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (803475757/2000000000) := imul_nn (790180323/2000000000) (803475757/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2289289487/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9312706887/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2828899063/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11469967191/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1992215/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1992215/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3907/2048) (8169/1048576) (by norm_num) hx7
  have hc7 : (-168966497/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3232178359/10000000000) := cos_encl2 _ (3907/2048) (isub (-168966497/500000000) (-3232178359/10000000000) (imul_py (-330580431/1000000000) (-3305703989/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-7352563/1000000000) (7352563/1000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4705868869/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9463532313/10000000000) := sin_encl2 _ (3907/2048) (iadd (4705868869/5000000000) (9463532313/10000000000) (imul_nn (9437491823/10000000000) (2359444557/2500000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-5150817/2000000000) (5150817/2000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1277267143/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-240643321/2000000000) := imul_px (-1277267143/10000000000) (-240643321/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (43795383/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (894220089/2500000000) := imul_nn (43795383/125000000) (894220089/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (17037048753/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17422197169/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3266852893/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13258407369/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (532337/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (536719/262144) := imul_nn (532337/262144) (536719/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (261/128) (2191/262144) (by norm_num) hx8
  have hc8 : (-917596123/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4438657349/10000000000) := cos_encl2 _ (261/128) (isub (-917596123/2000000000) (-4438657349/10000000000) (imul_py (-902679561/2000000000) (-4513240159/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-7458281/1000000000) (7458281/1000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8885487071/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1120155591/1250000000) := sin_encl2 _ (261/128) (iadd (8885487071/10000000000) (1120155591/1250000000) (imul_nn (4461605029/5000000000) (8923521741/10000000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-37722987/10000000000) (37722987/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1622096759/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-77200663/500000000) := imul_px (-1622096759/10000000000) (-77200663/500000000) hp8 hc8 (by norm_num)
  have hi8 : (3090869329/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3168279739/10000000000) := imul_nn (3090869329/10000000000) (3168279739/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7707475997/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15878183909/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29225692473/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29685094477/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1587818391/2000000000) (-1896761671/2500000000) hM hS8 (by norm_num)
  have e2 := imul_nn (5708143061/2000000000) (7305316219/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-1622096759/1250000000) (-77200663/62500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3812424639/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (580132007/625000000) := iadd (3812424639/5000000000) (580132007/625000000) (iadd (412032467/200000000) (1352138637/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1881708007/1250000000) (7815043643/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14842547239/10000000000) (-7192260257/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (3090869329/1250000000) (3168279739/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2045973329/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5745679893/10000000000) := isub (2045973329/5000000000) (5745679893/10000000000) (isub (2943818457/1000000000) (1218905381/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3812424639/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2045973329/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (65/128) (63/64) (1482911/4194304) (3812424639/5000000000) (2045973329/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (125/128) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (125/128) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (354891/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (357813/524288) := imul_nn (354891/524288) (357813/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (87/128) (1461/524288) (by norm_num) hx2
  have hc2 : (970018273/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (779520719/1000000000) := cos_encl2 _ (87/128) (isub (970018273/1250000000) (779520719/1000000000) (imul_nn (7777661587/10000000000) (7777691787/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-17515403/10000000000) (17515403/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3131901007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3153586809/5000000000) := sin_encl2 _ (87/128) (iadd (3131901007/5000000000) (3153586809/5000000000) (imul_nn (6285475613/10000000000) (6285500019/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-21673599/10000000000) (21673599/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (678517803/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (21929107/40000000) := imul_nn (678517803/1250000000) (21929107/40000000) hp2 hc2 (by norm_num)
  have hi2 : (4381465071/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (443576039/1000000000) := imul_nn (4381465071/10000000000) (443576039/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1928517803/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (61929107/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4381465071/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (443576039/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (1124965/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1124965/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1103/1024) (4507/1048576) (by norm_num) hx3
  have hc3 : (2350259887/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9552529/20000000) := cos_encl2 _ (1103/1024) (isub (2350259887/5000000000) (9552529/20000000) (imul_nn (4738370251/10000000000) (4738414023/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-37850477/10000000000) (37850477/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8785653961/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8826468707/10000000000) := sin_encl2 _ (1103/1024) (iadd (8785653961/10000000000) (8826468707/10000000000) (imul_nn (8806020661/10000000000) (8806102007/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-203667/100000000) (203667/100000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1333828929/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (17087573/62500000) := imul_nn (1333828929/5000000000) (17087573/62500000) hp3 hc3 (by norm_num)
  have hi3 : (2493034809/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5052414609/10000000000) := imul_nn (2493034809/5000000000) (5052414609/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9047900141/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1821628843/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9367534689/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9488174999/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (1419565/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1431251/1048576) := imul_nn (1419565/1048576) (1431251/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (87/64) (5843/1048576) (by norm_num) hx4
  have hc4 : (408796577/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1076490171/5000000000) := cos_encl2 _ (87/64) (isub (408796577/2000000000) (1076490171/5000000000) (imul_nn (2098465323/10000000000) (131156119/625000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-27241219/5000000000) (27241219/5000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (390619643/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9789029873/10000000000) := sin_encl2 _ (87/64) (iadd (390619643/400000000) (9789029873/10000000000) (imul_nn (391087383/400000000) (9777336373/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-23387/20000000) (23387/20000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1000091977/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (212978923/2000000000) := imul_nn (1000091977/10000000000) (212978923/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (955623391/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2420896511/5000000000) := imul_nn (955623391/2000000000) (2420896511/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (19095892259/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3856236609/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3536412911/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14329968021/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (25751/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25961/16384) := imul_nn (25751/16384) (25961/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (101/64) (105/16384) (by norm_num) hx5
  have hc5 : (-137371271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9199377/10000000000) := cos_encl2 _ (101/64) (isub (-137371271/10000000000) (-9199377/10000000000) (imul_py (-73286077/10000000000) (-73284571/10000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-32042597/5000000000) (32042597/5000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9999056433/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5000100561/5000000000) := sin_encl2 _ (101/64) (iadd (9999056433/10000000000) (5000100561/5000000000) (imul_nn (9999526101/10000000000) (4999865727/5000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-117417/2500000000) (117417/2500000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-60666703/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1002979/2500000000) := imul_px (-60666703/10000000000) (-1002979/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2180331237/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1104086789/2500000000) := imul_nn (2180331237/5000000000) (1104086789/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4758806389/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19277171129/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9253157059/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18746315177/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp29 rp30 h1 h2
  have hx6 : (1834761/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1849591/1048576) := imul_nn (1834761/1048576) (1849591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1799/1024) (7415/1048576) (by norm_num) hx6
  have hc6 : (-959588889/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1780142073/10000000000) := cos_encl2 _ (1799/1024) (isub (-959588889/5000000000) (-1780142073/10000000000) (imul_py (-36993661/200000000) (-1849636801/10000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-8686841/1250000000) (8686841/1250000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4907059563/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9840524893/10000000000) := sin_encl2 _ (1799/1024) (iadd (4907059563/5000000000) (9840524893/10000000000) (imul_nn (9827199151/10000000000) (2456861217/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-523201/400000000) (523201/400000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-154522033/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-706675897/10000000000) := imul_px (-154522033/2000000000) (-706675897/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (194799099/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3961534803/10000000000) := imul_nn (194799099/500000000) (3961534803/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (18262615391/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (72540997/39062500) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11201148049/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1135392499/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp31 rp32 h1 h2
  have hx7 : (1992215/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1992215/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3907/2048) (8169/1048576) (by norm_num) hx7
  have hc7 : (-168966497/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3232178359/10000000000) := cos_encl2 _ (3907/2048) (isub (-168966497/500000000) (-3232178359/10000000000) (imul_py (-330580431/1000000000) (-3305703989/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-7352563/1000000000) (7352563/1000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4705868869/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9463532313/10000000000) := sin_encl2 _ (3907/2048) (iadd (4705868869/5000000000) (9463532313/10000000000) (imul_nn (9437491823/10000000000) (2359444557/2500000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-5150817/2000000000) (5150817/2000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1257996529/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-14813289/125000000) := imul_px (-1257996529/10000000000) (-14813289/125000000) hp7 hc7 (by norm_num)
  have hi7 : (1725384873/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (880728651/2500000000) := imul_nn (1725384873/5000000000) (880728651/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (8502309431/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1086589507/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6463266461/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3278845573/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-534805773/625000000) (-8236612261/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25247134613/10000000000) (3227613611/1250000000) hT hI7 (by norm_num)
  have e3 := icmul (-8805975703/10000000000) (-103693023/125000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3942133271/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9288854787/10000000000) := iadd (3942133271/5000000000) (9288854787/10000000000) (iadd (3338048449/2000000000) (17584296627/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16606073107/10000000000) (534805773/312500000) hT hS7 (by norm_num)
  have f2 := imul_py (-3227613611/2500000000) (-782661173/625000000) hM hI7 (by norm_num)
  have f3 := icmul (12077694111/5000000000) (6165100557/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4468249647/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2934425479/5000000000) := isub (4468249647/10000000000) (2934425479/5000000000) (isub (46605843/16000000) (1501211959/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3942133271/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4468249647/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (65/128) (33/64) (63/64) (3122761/8388608) (3942133271/5000000000) (4468249647/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (31/32) ≤ t) (h4 : t ≤ (125/128)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (125/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (88013/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88755/131072) := imul_nn (88013/131072) (88755/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1381/2048) (371/131072) (by norm_num) hx2
  have hc2 : (7793635511/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (978626511/1250000000) := cos_encl2 _ (1381/2048) (isub (7793635511/10000000000) (978626511/1250000000) (imul_nn (7811308153/10000000000) (3905669723/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8836321/5000000000) (8836321/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (388843737/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6265744883/10000000000) := sin_encl2 _ (1381/2048) (iadd (388843737/625000000) (6265744883/10000000000) (imul_nn (6243609831/10000000000) (1560908711/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22110039/10000000000) (22110039/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1078568687/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (21905263/40000000) := imul_nn (1078568687/2000000000) (21905263/40000000) hp2 hc2 (by norm_num)
  have hi2 : (4304996591/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1095706489/2500000000) := imul_nn (4304996591/10000000000) (1095706489/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3078568687/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (61905263/40000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4304996591/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1095706489/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3 : (1115533/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1124979/1048576) := imul_nn (1115533/1048576) (1124979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (547/512) (4723/1048576) (by norm_num) hx3
  have hc3 : (597012897/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4855102759/10000000000) := cos_encl2 _ (547/512) (isub (597012897/1250000000) (4855102759/10000000000) (imul_nn (2407789271/5000000000) (4815627393/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-19737683/5000000000) (19737683/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8742336731/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8785806771/10000000000) := sin_encl2 _ (547/512) (iadd (8742336731/10000000000) (8785806771/10000000000) (imul_nn (8764027299/10000000000) (8764116203/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2711321/1250000000) (2711321/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (66610537/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2755388863/10000000000) := imul_nn (66610537/250000000) (2755388863/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4877044929/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4986158961/10000000000) := imul_nn (4877044929/10000000000) (4986158961/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3611452983/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18231704613/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (114775519/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9368984917/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4 : (703849/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (709783/524288) := imul_nn (703849/524288) (709783/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2761/2048) (2967/524288) (by norm_num) hx4
  have hc4 : (215293787/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (565840359/2500000000) := cos_encl2 _ (2761/2048) (isub (215293787/1000000000) (565840359/2500000000) (imul_nn (2208131973/10000000000) (2208167333/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-55194103/10000000000) (55194103/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9740500761/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9765649433/10000000000) := sin_encl2 _ (2761/2048) (iadd (9740500761/10000000000) (9765649433/10000000000) (imul_nn (9752997009/10000000000) (1950630637/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1562031/1250000000) (1562031/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1030829857/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1107431481/10000000000) := imul_nn (1030829857/10000000000) (1107431481/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2331883133/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4778197349/10000000000) := imul_nn (2331883133/5000000000) (4778197349/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4772023693/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9669568047/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6922903893/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7073591133/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1648065/1048576) := imul_nn (1634879/1048576) (1648065/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1603/1024) (6593/1048576) (by norm_num) hx5
  have hc5 : (-9209769/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116540979/10000000000) := cos_encl2 _ (1603/1024) (isub (-9209769/10000000000) (116540979/10000000000) (imul_nn (26832537/5000000000) (6708267/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-62874843/10000000000) (62874843/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (99993209/100000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000193427/10000000000) := sin_encl2 _ (1603/1024) (iadd (99993209/100000000) (10000193427/10000000000) (imul_nn (999965833/1000000000) (9999855997/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-33743/1000000000) (33743/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1004113/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (25412209/5000000000) := imul_px (-1004113/2500000000) (25412209/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4252482333/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4361161307/10000000000) := imul_nn (4252482333/10000000000) (4361161307/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (238550979/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (302968133/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18098290119/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18508343573/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6 : (909947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (917381/524288) := imul_nn (909947/524288) (917381/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3569/2048) (3717/524288) (by norm_num) hx6
  have hc6 : (-1780195607/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-820224813/5000000000) := cos_encl2 _ (3569/2048) (isub (-1780195607/10000000000) (-820224813/5000000000) (imul_py (-1710344109/10000000000) (-427575281/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-34925749/5000000000) (34925749/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1968055453/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9864776241/10000000000) := sin_encl2 _ (3569/2048) (iadd (1968055453/2000000000) (9864776241/10000000000) (imul_nn (9852402947/10000000000) (9852650559/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6062841/5000000000) (6062841/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-8833721/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-126648453/2000000000) := imul_px (-8833721/125000000) (-126648453/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1899259621/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3916094643/10000000000) := imul_nn (1899259621/5000000000) (3916094643/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (114858629/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18756718247/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21896809361/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2803054777/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp50 rp51 h1 h2
  have hx7 : (494103/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (498153/262144) := imul_nn (494103/262144) (498153/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (969/512) (2025/262144) (by norm_num) hx7
  have hc7 : (-808964207/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-154459847/500000000) := cos_encl2 _ (969/512) (isub (-808964207/2500000000) (-154459847/500000000) (imul_py (-197660879/625000000) (-395309963/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18320691/2500000000) (18320691/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2365505249/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9511164307/10000000000) := sin_encl2 _ (969/512) (iadd (2365505249/2500000000) (9511164307/10000000000) (imul_nn (1185806391/1250000000) (379469367/400000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6107533/2500000000) (6107533/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1186412779/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-274680013/2500000000) := imul_px (-1186412779/10000000000) (-274680013/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3365312219/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (348722687/1000000000) := imul_nn (3365312219/10000000000) (348722687/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (17190967861/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3531599639/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1263106079/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12955832543/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2138273219/2500000000) (-1007283273/1250000000) hM hS7 (by norm_num)
  have e2 := imul_nn (611817007/250000000) (6326090109/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-8304889453/10000000000) (-1922760091/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7614697951/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (149297717/156250000) := iadd (7614697951/10000000000) (149297717/156250000) (iadd (3979896851/2500000000) (4311523563/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3330750023/2000000000) (17244138863/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12550962777/10000000000) (-1184161949/1000000000) hM hI7 (by norm_num)
  have f3 := icmul (23557185533/10000000000) (2441058809/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (816956303/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6237916107/10000000000) := isub (816956303/2000000000) (6237916107/10000000000) (isub (5699073921/2000000000) (744877541/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7614697951/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (816956303/2000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (125/128) (6151293/16777216) (7614697951/10000000000) (816956303/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (125/128) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (125/128) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (354891/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (357813/524288) := imul_nn (354891/524288) (357813/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (87/128) (1461/524288) (by norm_num) hx2
  have hc2 : (970018273/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (779520719/1000000000) := cos_encl2 _ (87/128) (isub (970018273/1250000000) (779520719/1000000000) (imul_nn (7777661587/10000000000) (7777691787/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-17515403/10000000000) (17515403/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3131901007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3153586809/5000000000) := sin_encl2 _ (87/128) (iadd (3131901007/5000000000) (3153586809/5000000000) (imul_nn (6285475613/10000000000) (6285500019/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-21673599/10000000000) (21673599/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1073934067/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2726334781/5000000000) := imul_nn (1073934067/2000000000) (2726334781/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (541783477/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2205902471/5000000000) := imul_nn (541783477/1250000000) (2205902471/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3073934067/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7726334781/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (541783477/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2205902471/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp42 rp43 h1 h2
  have hx3 : (1124965/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1124965/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1103/1024) (4507/1048576) (by norm_num) hx3
  have hc3 : (2350259887/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9552529/20000000) := cos_encl2 _ (1103/1024) (isub (2350259887/5000000000) (9552529/20000000) (imul_nn (4738370251/10000000000) (4738414023/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-37850477/10000000000) (37850477/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8785653961/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8826468707/10000000000) := sin_encl2 _ (1103/1024) (iadd (8785653961/10000000000) (8826468707/10000000000) (imul_nn (8806020661/10000000000) (8806102007/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-203667/100000000) (203667/100000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (524451227/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1355323117/5000000000) := imul_nn (524451227/2000000000) (1355323117/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4901210101/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2504617799/5000000000) := imul_nn (4901210101/10000000000) (2504617799/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1799192647/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4540828949/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9235477917/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (471052027/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp44 rp45 h1 h2
  have hx4 : (1419565/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1431251/1048576) := imul_nn (1419565/1048576) (1431251/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (87/64) (5843/1048576) (by norm_num) hx4
  have hc4 : (408796577/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1076490171/5000000000) := cos_encl2 _ (87/64) (isub (408796577/2000000000) (1076490171/5000000000) (imul_nn (2098465323/10000000000) (131156119/625000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-27241219/5000000000) (27241219/5000000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (390619643/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9789029873/10000000000) := sin_encl2 _ (87/64) (iadd (390619643/400000000) (9789029873/10000000000) (imul_nn (391087383/400000000) (9777336373/10000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-23387/20000000) (23387/20000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (30583189/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1053423537/10000000000) := imul_nn (30583189/312500000) (1053423537/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2337865833/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (191585483/400000000) := imul_nn (2337865833/5000000000) (191585483/400000000) hp4 hs4 (by norm_num)
  have hS4 : (9485294259/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19216739333/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13911209583/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2842135523/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (25751/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (25961/16384) := imul_nn (25751/16384) (25961/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (101/64) (105/16384) (by norm_num) hx5
  have hc5 : (-137371271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9199377/10000000000) := cos_encl2 _ (101/64) (isub (-137371271/10000000000) (-9199377/10000000000) (imul_py (-73286077/10000000000) (-73284571/10000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-32042597/5000000000) (32042597/5000000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9999056433/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5000100561/5000000000) := sin_encl2 _ (101/64) (iadd (9999056433/10000000000) (5000100561/5000000000) (imul_nn (9999526101/10000000000) (4999865727/5000000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-117417/2500000000) (117417/2500000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-59908669/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-978071/2500000000) := imul_px (-59908669/10000000000) (-978071/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4252369861/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2180582331/5000000000) := imul_nn (4252369861/10000000000) (2180582331/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (18910679849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19212827049/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4540894861/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18571842277/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6 : (1834761/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1849591/1048576) := imul_nn (1834761/1048576) (1849591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1799/1024) (7415/1048576) (by norm_num) hx6
  have hc6 : (-959588889/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1780142073/10000000000) := cos_encl2 _ (1799/1024) (isub (-959588889/5000000000) (-1780142073/10000000000) (imul_py (-36993661/200000000) (-1849636801/10000000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-8686841/1250000000) (8686841/1250000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4907059563/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9840524893/10000000000) := sin_encl2 _ (1799/1024) (iadd (4907059563/5000000000) (9840524893/10000000000) (imul_nn (9827199151/10000000000) (2456861217/2500000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-523201/400000000) (523201/400000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-761870481/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-137433199/2000000000) := imul_px (-761870481/10000000000) (-137433199/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3788421743/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3906467403/10000000000) := imul_nn (3788421743/10000000000) (3906467403/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2268601171/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9262830527/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21952001187/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (280978871/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp50 rp51 h1 h2
  have hx7 : (1992215/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1992215/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3907/2048) (8169/1048576) (by norm_num) hx7
  have hc7 : (-168966497/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3232178359/10000000000) := cos_encl2 _ (3907/2048) (isub (-168966497/500000000) (-3232178359/10000000000) (imul_py (-330580431/1000000000) (-3305703989/10000000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-7352563/1000000000) (7352563/1000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4705868869/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9463532313/10000000000) := sin_encl2 _ (3907/2048) (iadd (4705868869/5000000000) (9463532313/10000000000) (imul_nn (9437491823/10000000000) (2359444557/2500000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-5150817/2000000000) (5150817/2000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1239016569/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1149573577/10000000000) := imul_px (-1239016569/10000000000) (-1149573577/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (334742821/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3469762807/10000000000) := imul_nn (334742821/1000000000) (3469762807/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16909792799/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17376087477/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25299429397/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25948072487/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp52 rp53 h1 h2
  have hx8 : (532337/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (536719/262144) := imul_nn (532337/262144) (536719/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (261/128) (2191/262144) (by norm_num) hx8
  have hc8 : (-917596123/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4438657349/10000000000) := cos_encl2 _ (261/128) (isub (-917596123/2000000000) (-4438657349/10000000000) (imul_py (-902679561/2000000000) (-4513240159/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-7458281/1000000000) (7458281/1000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8885487071/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1120155591/1250000000) := sin_encl2 _ (261/128) (iadd (8885487071/10000000000) (1120155591/1250000000) (imul_nn (4461605029/5000000000) (8923521741/10000000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-37722987/10000000000) (37722987/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1570239873/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-735283609/5000000000) := imul_px (-1570239873/10000000000) (-735283609/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1471921009/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1533496429/5000000000) := imul_nn (1471921009/5000000000) (1533496429/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7669776463/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15905520259/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5648654283/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5803013069/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-963029547/1250000000) (-3595207717/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (27581319741/10000000000) (28561704949/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1570239873/1250000000) (-735283609/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7315164381/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9606751771/10000000000) := iadd (7315164381/10000000000) (9606751771/10000000000) (iadd (3975416673/2000000000) (4274257903/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7490016077/5000000000) (3131399301/2000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14054172277/10000000000) (-529561339/400000000) hM hI8 (by norm_num)
  have f3 := icmul (1471921009/625000000) (1533496429/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (736624553/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (3080216319/5000000000) := isub (736624553/2000000000) (3080216319/5000000000) (isub (28219065629/10000000000) (14855584391/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7315164381/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (736624553/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (33/64) (17/32) (63/64) (5742015/16777216) (7315164381/10000000000) (736624553/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (31/32) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (125/128) with g2 | g2
    · 
      rcases le_total σ (65/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (65/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (125/128) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (31/32) ≤ |s.im| → |s.im| ≤ (63/64) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c22
end EM

#print axioms EM.RB_T100_c22.zeta_ne_zero_rect
