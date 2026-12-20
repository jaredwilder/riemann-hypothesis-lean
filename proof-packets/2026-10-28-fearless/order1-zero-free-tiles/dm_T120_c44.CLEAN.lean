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

namespace RB_T120_c44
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

theorem pt0 : ((7445358461/10000000000) ≤ Real.cos (1497/2048) ∧ Real.cos (1497/2048) ≤ (3722679231/5000000000)) ∧ ((3337912423/5000000000) ≤ Real.sin (1497/2048) ∧ Real.sin (1497/2048) ≤ (6675824847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4005389099/10000000000) ≤ Real.cos (2373/2048) ∧ Real.cos (2373/2048) ≤ (40053891/100000000)) ∧ ((9162797507/10000000000) ≤ Real.sin (2373/2048) ∧ Real.sin (2373/2048) ≤ (2290699377/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((543336261/5000000000) ≤ Real.cos (1497/1024) ∧ Real.cos (1497/1024) ≤ (1086672523/10000000000)) ∧ ((9940781801/10000000000) ≤ Real.sin (1497/1024) ∧ Real.sin (1497/1024) ≤ (4970390901/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-630662163/5000000000) ≤ Real.cos (869/512) ∧ Real.cos (869/512) ≤ (-50452973/400000000)) ∧ ((9920134119/10000000000) ≤ Real.sin (869/512) ∧ Real.sin (869/512) ≤ (248003353/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1166238519/2000000000) ≤ Real.cos (1123/512) ∧ Real.cos (1123/512) ≤ (-2915596297/5000000000)) ∧ ((4061932819/5000000000) ≤ Real.sin (1123/512) ∧ Real.sin (1123/512) ≤ (8123865639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6791371633/10000000000) ≤ Real.cos (2373/1024) ∧ Real.cos (2373/1024) ≤ (-424460727/625000000)) ∧ ((7340113851/10000000000) ≤ Real.sin (2373/1024) ∧ Real.sin (2373/1024) ≤ (1835028463/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3699774667/5000000000) ≤ Real.cos (1511/2048) ∧ Real.cos (1511/2048) ≤ (1479909867/2000000000)) ∧ ((269062579/400000000) ≤ Real.sin (1511/2048) ∧ Real.sin (1511/2048) ≤ (1681641119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((244451607/625000000) ≤ Real.cos (1197/1024) ∧ Real.cos (1197/1024) ≤ (3911225713/10000000000)) ∧ ((1150423247/1250000000) ≤ Real.sin (1197/1024) ∧ Real.sin (1197/1024) ≤ (9203385977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((191105331/2000000000) ≤ Real.cos (3021/2048) ∧ Real.cos (3021/2048) ≤ (1866263/19531250)) ∧ ((4977121879/5000000000) ≤ Real.sin (3021/2048) ∧ Real.sin (3021/2048) ≤ (9954243759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-1648293077/5000000000) ≤ Real.cos (3905/2048) ∧ Real.cos (3905/2048) ≤ (-3296586153/10000000000)) ∧ ((9441002051/10000000000) ≤ Real.sin (3905/2048) ∧ Real.sin (3905/2048) ≤ (2360250513/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-2397147239/5000000000) ≤ Real.cos (4241/2048) ∧ Real.cos (4241/2048) ≤ (-4794294477/10000000000)) ∧ ((8775804263/10000000000) ≤ Real.sin (4241/2048) ∧ Real.sin (4241/2048) ≤ (1096975533/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-2994369791/5000000000) ≤ Real.cos (1133/512) ∧ Real.cos (1133/512) ≤ (-5988739581/10000000000)) ∧ ((500527059/625000000) ≤ Real.sin (1133/512) ∧ Real.sin (1133/512) ≤ (1601686589/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1388092537/2000000000) ≤ Real.cos (1197/512) ∧ Real.cos (1197/512) ≤ (-1735115671/2500000000)) ∧ ((3599651987/5000000000) ≤ Real.sin (1197/512) ∧ Real.sin (1197/512) ≤ (287972159/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-1925889507/2500000000) ≤ Real.cos (2509/1024) ∧ Real.cos (2509/1024) ≤ (-7703558027/10000000000)) ∧ ((6376142541/10000000000) ≤ Real.sin (2509/1024) ∧ Real.sin (2509/1024) ≤ (3188071271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (638578087/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1033462429/2000000000) := imul_nn (638578087/1250000000) (1033462429/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4577248617/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4636611367/10000000000) := imul_nn (4577248617/10000000000) (4636611367/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1888578087/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3033462429/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4577248617/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4636611367/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (136827037/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2260801877/10000000000) := imul_nn (136827037/625000000) (2260801877/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (316027499/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (512311949/1000000000) := imul_nn (316027499/625000000) (512311949/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (2162232161/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8714057011/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9633688601/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9759730857/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (483175991/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (276076049/5000000000) := imul_nn (483175991/10000000000) (276076049/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4704840323/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1190786477/2500000000) := imul_nn (4704840323/10000000000) (1190786477/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (17781033279/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (449506653/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3584632231/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2904575353/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-569038251/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-497476257/10000000000) := imul_px (-569038251/10000000000) (-497476257/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4161871257/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (422295723/1000000000) := imul_nn (4161871257/10000000000) (422295723/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (4302998757/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17482789863/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18500400181/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3749166799/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-620611777/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-232499311/2000000000) := imul_px (-620611777/5000000000) (-232499311/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3604381987/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (147035657/400000000) := imul_nn (3604381987/10000000000) (147035657/400000000) hp6 hs6 (by norm_num)
  have hS6 : (7985385737/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4080073327/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2763097771/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1121086271/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1071143/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1080793/524288) := imul_nn (1071143/524288) (1080793/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4203/2048) (4825/524288) (by norm_num) hx7
  have hc7 : (-1178053581/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-284305131/625000000) := cos_encl2 _ (4203/2048) (isub (-1178053581/2500000000) (-284305131/625000000) (imul_py (-2315323129/5000000000) (-2315225081/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40784033/5000000000) (40784033/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2205063553/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8905860827/10000000000) := sin_encl2 _ (4203/2048) (iadd (2205063553/2500000000) (8905860827/10000000000) (imul_nn (2215717463/2500000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1065391/250000000) (1065391/250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-104748273/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-796734833/5000000000) := imul_px (-104748273/625000000) (-796734833/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3089727813/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3167508019/10000000000) := imul_nn (3089727813/10000000000) (3167508019/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7147399553/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7363411821/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25194509981/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25589233439/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310333/1048576) := imul_nn (2289475/1048576) (2310333/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (10429/1048576) (by norm_num) hx8
  have hc8 : (-5911991503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2875052637/5000000000) := cos_encl2 _ (1123/512) (isub (-5911991503/10000000000) (-2875052637/5000000000) (imul_py (-1166238519/2000000000) (-2915452091/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20199727/2500000000) (20199727/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065467549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (51136637/62500000) := sin_encl2 _ (1123/512) (iadd (8065467549/10000000000) (51136637/62500000) (imul_nn (812346383/1000000000) (8123865639/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-57996281/10000000000) (57996281/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1958697877/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-187436281/1000000000) := imul_px (-1958697877/10000000000) (-187436281/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2629101851/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1355363549/5000000000) := imul_nn (2629101851/10000000000) (1355363549/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (12336101229/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (401639401/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3477951479/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28299960537/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2419149/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2440755/1048576) := imul_nn (2419149/1048576) (2440755/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2373/1024) (10803/1048576) (by norm_num) hx9
  have hc9 : (-6866993477/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6715389361/10000000000) := cos_encl2 _ (2373/1024) (isub (-6866993477/10000000000) (-6715389361/10000000000) (imul_py (-6791371633/10000000000) (-1358202241/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-18905461/2500000000) (18905461/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7269755899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1482016451/2000000000) := sin_encl2 _ (2373/1024) (iadd (7269755899/10000000000) (1482016451/2000000000) (imul_nn (3669862151/5000000000) (1835028463/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-69968403/10000000000) (69968403/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-534275769/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2054351131/10000000000) := imul_px (-534275769/2500000000) (-2054351131/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2223941227/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2306119793/10000000000) := imul_nn (2223941227/10000000000) (2306119793/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10198998153/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10798109701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30047553059/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3060608033/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-5061613923/10000000000) (-4701100711/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31549930711/10000000000) (648466327/200000000) hT hI9 (by norm_num)
  have e3 := icmul (-4808481921/2500000000) (-18489160179/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (453399319/625000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (461652773/500000000) := iadd (453399319/625000000) (461652773/500000000) (iadd (6622079197/2500000000) (27722215639/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (535447403/500000000) (2287849493/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2869320031/2000000000) (-3462510997/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (20015471043/10000000000) (20755078137/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3803913911/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5770376577/10000000000) := isub (3803913911/10000000000) (5770376577/10000000000) (isub (1534937003/625000000) (1289292381/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (453399319/625000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3803913911/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (17/32) (69/128) (339/320) (5221301/16777216) (453399319/625000000) (3803913911/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5081035223/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2569702779/5000000000) := imul_nn (5081035223/10000000000) (2569702779/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1138132219/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2305785441/5000000000) := imul_nn (1138132219/2500000000) (2305785441/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15081035223/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7569702779/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1138132219/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2305785441/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2170523189/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2241480503/10000000000) := imul_nn (2170523189/10000000000) (2241480503/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (39165837/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5079336041/10000000000) := imul_nn (39165837/78125000) (5079336041/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4312889603/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17380886061/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2391439003/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9690906923/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (119492803/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3413777/62500000) := imul_nn (119492803/2500000000) (3413777/62500000) hp4 hc4 (by norm_num)
  have hi4 : (2327079859/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2355918667/5000000000) := imul_nn (2327079859/5000000000) (2355918667/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2216191203/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17927090381/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1421991573/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14402744257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-112385631/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-491260253/10000000000) := imul_px (-112385631/2000000000) (-491260253/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1027467089/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2085095827/5000000000) := imul_nn (1027467089/2500000000) (2085095827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17167601469/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1089739383/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9164892043/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18572935911/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-305992427/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1146337163/10000000000) := imul_px (-305992427/2500000000) (-1146337163/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3554278937/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3624794051/10000000000) := imul_nn (3554278937/10000000000) (3624794051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15943631761/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3257898593/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21884063023/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11098864981/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (1071143/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1080793/524288) := imul_nn (1071143/524288) (1080793/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4203/2048) (4825/524288) (by norm_num) hx7
  have hc7 : (-1178053581/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-284305131/625000000) := cos_encl2 _ (4203/2048) (isub (-1178053581/2500000000) (-284305131/625000000) (imul_py (-2315323129/5000000000) (-2315225081/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40784033/5000000000) (40784033/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2205063553/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8905860827/10000000000) := sin_encl2 _ (4203/2048) (iadd (2205063553/2500000000) (8905860827/10000000000) (imul_nn (2215717463/2500000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1065391/250000000) (1065391/250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-206335777/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1569428441/10000000000) := imul_px (-206335777/1250000000) (-1569428441/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3043112027/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (779929599/2500000000) := imul_nn (3043112027/10000000000) (779929599/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2858589109/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3680016131/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (498543501/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12658724179/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-3392514871/5000000000) (-129529819/200000000) hM hS7 (by norm_num)
  have e2 := imul_nn (13086766901/5000000000) (5364134371/2000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1444350439/1250000000) (-10985999087/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1958425137/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4679090909/5000000000) := iadd (1958425137/2500000000) (4679090909/5000000000) (iadd (969425203/500000000) (4068836181/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7503796411/5000000000) (3898517089/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11669761353/10000000000) (-5647563097/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (21301784189/10000000000) (5459507193/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1116172561/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (74525569/125000000) := isub (1116172561/2500000000) (74525569/125000000) (isub (3287839877/1250000000) (27263829709/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1958425137/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1116172561/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (69/128) (35/64) (339/320) (2938525/8388608) (1958425137/2500000000) (1116172561/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (192493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (194323/262144) := imul_nn (192493/262144) (194323/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1511/2048) (915/262144) (by norm_num) hx2
  have hc2 : (3688012767/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7423028059/10000000000) := cos_encl2 _ (1511/2048) (isub (3688012767/5000000000) (7423028059/10000000000) (imul_nn (3699752129/5000000000) (1479909867/2000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-5869681/2500000000) (5869681/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1675173939/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6752392219/10000000000) := sin_encl2 _ (1511/2048) (iadd (1675173939/2500000000) (6752392219/10000000000) (imul_nn (6726523499/10000000000) (1681641119/2500000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-25827743/10000000000) (25827743/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5076312203/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2568201023/5000000000) := imul_nn (5076312203/10000000000) (2568201023/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4611538217/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4672352163/10000000000) := imul_nn (4611538217/10000000000) (4672352163/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15076312203/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7568201023/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4611538217/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4672352163/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1220279/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1220279/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1197/1024) (5449/1048576) (by norm_num) hx3
  have hc3 : (3863346849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (791810353/2000000000) := cos_encl2 _ (1197/1024) (isub (3863346849/10000000000) (791810353/2000000000) (imul_nn (3911172901/10000000000) (3911225713/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-11956513/2500000000) (11956513/2500000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4591468373/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9223710941/10000000000) := sin_encl2 _ (1197/1024) (iadd (4591468373/5000000000) (9223710941/10000000000) (imul_nn (920326171/1000000000) (9203385977/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-5081241/2500000000) (5081241/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2136807431/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2208618159/10000000000) := imul_nn (2136807431/10000000000) (2208618159/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (158720601/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5145589571/10000000000) := imul_nn (158720601/312500000) (5145589571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8606559817/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3469004041/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9690597449/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4908970867/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1539931/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1553573/1048576) := imul_nn (1539931/1048576) (1553573/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3021/2048) (6821/1048576) (by norm_num) hx4
  have hc4 : (890753957/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1020279137/10000000000) := cos_encl2 _ (3021/2048) (isub (890753957/10000000000) (1020279137/10000000000) (imul_nn (477753219/5000000000) (1866263/19531250) pt38.1 hd4.1 (by norm_num)) (imul_px (-64752481/10000000000) (64752481/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947817437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (622528717/625000000) := sin_encl2 _ (3021/2048) (iadd (9947817437/10000000000) (622528717/625000000) (imul_nn (199080663/200000000) (9954243759/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-6215713/10000000000) (6215713/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (105475031/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (244255737/5000000000) := imul_nn (105475031/2500000000) (244255737/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1177930611/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2384542897/5000000000) := imul_nn (1177930611/2500000000) (2384542897/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8817509879/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17833531679/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14402319893/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1823378441/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (893763/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (893763/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3507/2048) (4029/524288) (by norm_num) hx5
  have hc5 : (-743705131/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-667606409/5000000000) := cos_encl2 _ (3507/2048) (isub (-743705131/5000000000) (-667606409/5000000000) (imul_py (-1411332377/10000000000) (-1411290703/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-15215577/2000000000) (15215577/2000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (988876811/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238843973/1250000000) := sin_encl2 _ (3507/2048) (iadd (988876811/1000000000) (1238843973/1250000000) (imul_nn (9899613787/10000000000) (9899906107/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-10845677/10000000000) (10845677/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-632561987/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-560740381/10000000000) := imul_px (-632561987/10000000000) (-560740381/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (415291969/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (421481887/1000000000) := imul_nn (415291969/1000000000) (421481887/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (17002457771/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8636395649/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18555239583/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9400923199/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1990349/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2008371/1048576) := imul_nn (1990349/1048576) (2008371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3905/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-675543593/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-401916577/1250000000) := cos_encl2 _ (3905/2048) (isub (-675543593/2000000000) (-401916577/1250000000) (imul_py (-1648293077/5000000000) (-3296464427/10000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-81131811/10000000000) (81131811/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2353081009/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9469331461/10000000000) := sin_encl2 _ (3905/2048) (iadd (2353081009/2500000000) (9469331461/10000000000) (imul_nn (1888130689/2000000000) (2360250513/2500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-28329409/10000000000) (28329409/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-162982407/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-611960741/5000000000) := imul_px (-162982407/1250000000) (-611960741/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (179140807/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3655330493/10000000000) := imul_nn (179140807/500000000) (3655330493/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3139719703/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2006108727/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22138055723/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22457176891/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2161585/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2181199/1048576) := imul_nn (2161585/1048576) (2181199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4241/2048) (9807/1048576) (by norm_num) hx7
  have hc7 : (-4876371803/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4712007467/10000000000) := cos_encl2 _ (4241/2048) (isub (-4876371803/10000000000) (-4712007467/10000000000) (imul_py (-2397147239/5000000000) (-599260599/1250000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-3283093/400000000) (3283093/400000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8730580919/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4410321893/5000000000) := sin_encl2 _ (4241/2048) (iadd (8730580919/10000000000) (4410321893/5000000000) (imul_nn (8775420441/10000000000) (1096975533/1250000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-22419761/5000000000) (22419761/5000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1734357531/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1650612349/10000000000) := imul_px (-1734357531/10000000000) (-1650612349/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (764578833/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (784299813/2500000000) := imul_nn (764578833/2500000000) (784299813/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1745530123/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14398257467/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5039274211/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25594376143/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (582713/262144) := imul_nn (577479/262144) (582713/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1133/512) (2617/262144) (by norm_num) hx8
  have hc8 : (-6068688271/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1477123117/2500000000) := cos_encl2 _ (1133/512) (isub (-6068688271/10000000000) (-1477123117/2500000000) (imul_py (-2994369791/5000000000) (-5988441157/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-79948689/10000000000) (79948689/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7948247913/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8068218909/10000000000) := sin_encl2 _ (1133/512) (iadd (7948247913/10000000000) (8068218909/10000000000) (imul_nn (8008033877/10000000000) (1601686589/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-14946491/2500000000) (14946491/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-125663311/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1925992311/10000000000) := imul_px (-125663311/625000000) (-1925992311/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1295445873/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2673076109/10000000000) := imul_nn (1295445873/5000000000) (2673076109/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1494203501/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3118066289/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27787262801/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7066863063/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1220279/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231177/524288) := imul_nn (1220279/524288) (1231177/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1197/512) (5449/524288) (by norm_num) hx9
  have hc9 : (-7015286079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1716316111/2500000000) := cos_encl2 _ (1197/512) (isub (-7015286079/10000000000) (-1716316111/2500000000) (imul_py (-1388092537/2000000000) (-3470043919/5000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-37411697/5000000000) (37411697/5000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (890847741/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1454287439/2000000000) := sin_encl2 _ (1197/512) (iadd (890847741/1250000000) (1454287439/2000000000) (imul_nn (1799728787/2500000000) (287972159/400000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-3606661/500000000) (3606661/500000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2183253779/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2100200453/10000000000) := imul_px (-2183253779/10000000000) (-2100200453/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (34065673/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2262971539/10000000000) := imul_nn (34065673/156250000) (2262971539/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (9770374229/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10372064703/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29967465873/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30530423791/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp45 rp46 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80645/32768) := imul_nn (79931/32768) (80645/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2509/1024) (357/32768) (by norm_num) hx10
  have hc10 : (-7773024669/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3816817097/5000000000) := cos_encl2 _ (2509/1024) (isub (-7773024669/10000000000) (-3816817097/5000000000) (imul_py (-1925889507/2500000000) (-1540620167/2000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-69466641/10000000000) (69466641/10000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3145917797/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6460071077/10000000000) := sin_encl2 _ (2509/1024) (iadd (3145917797/5000000000) (6460071077/10000000000) (imul_nn (6375764129/10000000000) (3188071271/5000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-16785707/2000000000) (16785707/2000000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-457478009/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-275790093/1250000000) := imul_px (-457478009/2000000000) (-275790093/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (113656607/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1901023463/10000000000) := imul_nn (113656607/625000000) (1901023463/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (935373023/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8165743959/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6357194317/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16215723627/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-3827692481/10000000000) (-1724594011/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33673263647/10000000000) (34661109253/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-457478009/200000000) (-275790093/125000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (1742917679/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9148713791/10000000000) := iadd (1742917679/2500000000) (9148713791/10000000000) (iadd (14922785583/5000000000) (31211921231/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7927286369/10000000000) (8727138857/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-15202240901/10000000000) (-14651346277/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (113656607/62500000) (1901023463/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (55756219/156250000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2872161319/5000000000) := isub (55756219/156250000) (2872161319/5000000000) (isub (11289316323/5000000000) (11964689879/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1742917679/2500000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (55756219/156250000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (17/32) (69/128) (171/160) (4937079/16777216) (1742917679/2500000000) (55756219/156250000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (192493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (194323/262144) := imul_nn (192493/262144) (194323/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1511/2048) (915/262144) (by norm_num) hx2
  have hc2 : (3688012767/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7423028059/10000000000) := cos_encl2 _ (1511/2048) (isub (3688012767/5000000000) (7423028059/10000000000) (imul_nn (3699752129/5000000000) (1479909867/2000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-5869681/2500000000) (5869681/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1675173939/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6752392219/10000000000) := sin_encl2 _ (1511/2048) (iadd (1675173939/2500000000) (6752392219/10000000000) (imul_nn (6726523499/10000000000) (1681641119/2500000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-25827743/10000000000) (25827743/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1262224309/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (638582799/1250000000) := imul_nn (1262224309/2500000000) (638582799/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4586633293/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4647118657/10000000000) := imul_nn (4586633293/10000000000) (4647118657/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3762224309/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1888582799/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4586633293/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4647118657/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (1220279/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1220279/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1197/1024) (5449/1048576) (by norm_num) hx3
  have hc3 : (3863346849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (791810353/2000000000) := cos_encl2 _ (1197/1024) (isub (3863346849/10000000000) (791810353/2000000000) (imul_nn (3911172901/10000000000) (3911225713/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-11956513/2500000000) (11956513/2500000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4591468373/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9223710941/10000000000) := sin_encl2 _ (1197/1024) (iadd (4591468373/5000000000) (9223710941/10000000000) (imul_nn (920326171/1000000000) (9203385977/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-5081241/2500000000) (5081241/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1059273029/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2189742761/10000000000) := imul_nn (1059273029/5000000000) (2189742761/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2517826539/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5101614087/10000000000) := imul_nn (2517826539/5000000000) (5101614087/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8583721647/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17298405153/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9622286371/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1218591593/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1539931/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1553573/1048576) := imul_nn (1539931/1048576) (1553573/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3021/2048) (6821/1048576) (by norm_num) hx4
  have hc4 : (890753957/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1020279137/10000000000) := cos_encl2 _ (3021/2048) (isub (890753957/10000000000) (1020279137/10000000000) (imul_nn (477753219/5000000000) (1866263/19531250) pt38.1 hd4.1 (by norm_num)) (imul_px (-64752481/10000000000) (64752481/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947817437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (622528717/625000000) := sin_encl2 _ (3021/2048) (iadd (9947817437/10000000000) (622528717/625000000) (imul_nn (199080663/200000000) (9954243759/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-6215713/10000000000) (6215713/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (41735541/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (30203077/625000000) := imul_nn (41735541/1000000000) (30203077/625000000) hp4 hc4 (by norm_num)
  have hi4 : (582620963/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (943542647/2000000000) := imul_nn (582620963/1250000000) (943542647/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1099049919/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3556330877/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (571330163/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14466445979/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (893763/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (893763/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3507/2048) (4029/524288) (by norm_num) hx5
  have hc5 : (-743705131/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-667606409/5000000000) := cos_encl2 _ (3507/2048) (isub (-743705131/5000000000) (-667606409/5000000000) (imul_py (-1411332377/10000000000) (-1411290703/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-15215577/2000000000) (15215577/2000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (988876811/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238843973/1250000000) := sin_encl2 _ (3507/2048) (iadd (988876811/1000000000) (1238843973/1250000000) (imul_nn (9899613787/10000000000) (9899906107/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-10845677/10000000000) (10845677/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-312329083/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-553733887/10000000000) := imul_px (-312329083/5000000000) (-553733887/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4101028639/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4162154981/10000000000) := imul_nn (4101028639/10000000000) (4162154981/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8480070269/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8613960249/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9192141357/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (29107189/15625000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (1990349/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2008371/1048576) := imul_nn (1990349/1048576) (2008371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3905/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-675543593/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-401916577/1250000000) := cos_encl2 _ (3905/2048) (isub (-675543593/2000000000) (-401916577/1250000000) (imul_py (-1648293077/5000000000) (-3296464427/10000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-81131811/10000000000) (81131811/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2353081009/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9469331461/10000000000) := sin_encl2 _ (3905/2048) (iadd (2353081009/2500000000) (9469331461/10000000000) (imul_nn (1888130689/2000000000) (2360250513/2500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-28329409/10000000000) (28329409/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-321433683/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1206908247/10000000000) := imul_px (-321433683/2500000000) (-1206908247/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (883253217/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (360451893/1000000000) := imul_nn (883253217/2500000000) (360451893/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (7837202903/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16021012251/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10958647791/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2223311989/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (2161585/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2181199/1048576) := imul_nn (2161585/1048576) (2181199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4241/2048) (9807/1048576) (by norm_num) hx7
  have hc7 : (-4876371803/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4712007467/10000000000) := cos_encl2 _ (4241/2048) (isub (-4876371803/10000000000) (-4712007467/10000000000) (imul_py (-2397147239/5000000000) (-599260599/1250000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-3283093/400000000) (3283093/400000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8730580919/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4410321893/5000000000) := sin_encl2 _ (4241/2048) (iadd (8730580919/10000000000) (4410321893/5000000000) (imul_nn (8775420441/10000000000) (1096975533/1250000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-22419761/5000000000) (22419761/5000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-53380953/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1625708993/10000000000) := imul_px (-53380953/312500000) (-1625708993/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3012173477/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3089866911/10000000000) := imul_nn (3012173477/10000000000) (3089866911/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1396621531/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7197651629/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24929469059/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25322986801/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp47 rp48 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (582713/262144) := imul_nn (577479/262144) (582713/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1133/512) (2617/262144) (by norm_num) hx8
  have hc8 : (-6068688271/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1477123117/2500000000) := cos_encl2 _ (1133/512) (isub (-6068688271/10000000000) (-1477123117/2500000000) (imul_py (-2994369791/5000000000) (-5988441157/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-79948689/10000000000) (79948689/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7948247913/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8068218909/10000000000) := sin_encl2 _ (1133/512) (iadd (7948247913/10000000000) (8068218909/10000000000) (imul_nn (8008033877/10000000000) (1601686589/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-14946491/2500000000) (14946491/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-989106587/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-473738989/2500000000) := imul_px (-989106587/5000000000) (-473738989/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1274570443/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1315000559/5000000000) := imul_nn (1274570443/5000000000) (1315000559/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1498500267/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6250173651/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5495721989/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27952987919/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1152375767/2000000000) (-5432063467/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (2911015241/1000000000) (29874755839/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-989106587/625000000) (-473738989/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7522568183/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (2320761181/2500000000) := iadd (7522568183/10000000000) (2320761181/2500000000) (iadd (933930943/400000000) (6110673093/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6349894881/5000000000) (667987309/500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12884580369/10000000000) (-12451245131/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1274570443/625000000) (1315000559/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4111025949/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5851199461/10000000000) := isub (4111025949/10000000000) (5851199461/10000000000) (isub (25151034893/10000000000) (26244326549/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7522568183/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4111025949/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (69/128) (35/64) (171/160) (5468877/16777216) (7522568183/10000000000) (4111025949/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/20) ≤ t) (h4 : t ≤ (339/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/20) ≤ t ∧ t ≤ (339/320) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (762955/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (769973/1048576) := imul_nn (762955/1048576) (769973/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1497/2048) (3509/1048576) (by norm_num) hx2
  have hc2 : (3711488251/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7467698731/10000000000) := cos_encl2 _ (1497/2048) (isub (3711488251/5000000000) (7467698731/10000000000) (imul_nn (7445316771/10000000000) (3722679231/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-22340269/10000000000) (22340269/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1330174399/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6700740317/10000000000) := sin_encl2 _ (1497/2048) (iadd (1330174399/2000000000) (6700740317/10000000000) (imul_nn (1335157493/2000000000) (6675824847/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2491547/1000000000) (2491547/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5026302261/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5111649863/10000000000) := imul_nn (5026302261/10000000000) (5111649863/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4503488989/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4586665793/10000000000) := imul_nn (4503488989/10000000000) (4586665793/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15026302261/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15111649863/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4503488989/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4586665793/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (604787/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (610189/524288) := imul_nn (604787/524288) (610189/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2373/2048) (2701/524288) (by norm_num) hx3
  have hc3 : (989532879/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (405259353/1000000000) := cos_encl2 _ (2373/2048) (isub (989532879/2500000000) (405259353/1000000000) (imul_nn (2002667973/5000000000) (40053891/100000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4720443/1000000000) (4720443/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2285510289/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4591716133/5000000000) := sin_encl2 _ (2373/2048) (iadd (2285510289/2500000000) (4591716133/5000000000) (imul_nn (4581337957/5000000000) (2290699377/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10317379/5000000000) (10317379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1066791181/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1111162297/5000000000) := imul_nn (1066791181/5000000000) (1111162297/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4927905423/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (629490943/1250000000) := imul_nn (4927905423/10000000000) (629490943/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (17159884623/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17333974457/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2357848603/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9622593337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4 : (1525911/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1539945/1048576) := imul_nn (1525911/1048576) (1539945/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1497/1024) (7017/1048576) (by norm_num) hx4
  have hc4 : (1020125147/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (576597783/5000000000) := cos_encl2 _ (1497/1024) (isub (1020125147/10000000000) (576597783/5000000000) (imul_nn (108664819/1000000000) (1086672523/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-66523043/10000000000) (66523043/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9933287277/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4974026871/5000000000) := sin_encl2 _ (1497/1024) (iadd (9933287277/10000000000) (4974026871/5000000000) (imul_nn (9940559217/10000000000) (4970390901/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-363597/500000000) (363597/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (467729293/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (540320603/10000000000) := imul_nn (467729293/10000000000) (540320603/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (910886169/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4661081389/10000000000) := imul_nn (910886169/2000000000) (4661081389/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4406903479/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (893714753/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13985825257/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7141837363/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5 : (1771603/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1787821/1048576) := imul_nn (1771603/1048576) (1787821/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (869/512) (8109/1048576) (by norm_num) hx5
  have hc5 : (-669020073/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-296142697/2500000000) := cos_encl2 _ (869/512) (isub (-669020073/5000000000) (-296142697/2500000000) (imul_py (-630662163/5000000000) (-78830413/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3835791/500000000) (3835791/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9910083227/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9929888377/10000000000) := sin_encl2 _ (869/512) (iadd (9910083227/10000000000) (9929888377/10000000000) (imul_nn (2479959371/2500000000) (248003353/250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-9754257/10000000000) (9754257/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-69363353/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-239530163/5000000000) := imul_px (-69363353/1250000000) (-239530163/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4007804141/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (164723393/400000000) := imul_nn (4007804141/10000000000) (164723393/400000000) hp5 hs5 (by norm_num)
  have hS5 : (4268176773/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8697617367/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8996814699/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18401759551/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (986265/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (995175/524288) := imul_nn (986265/524288) (995175/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1935/1024) (4455/524288) (by norm_num) hx6
  have hc6 : (-3215456789/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-305396477/1000000000) := cos_encl2 _ (1935/1024) (isub (-3215456789/10000000000) (-305396477/1000000000) (imul_py (-626953473/2000000000) (-1567327097/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-5043089/625000000) (5043089/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4734489559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2380648917/2500000000) := sin_encl2 _ (1935/1024) (iadd (4734489559/5000000000) (2380648917/2500000000) (imul_nn (9495615983/10000000000) (9495958803/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-5327373/2000000000) (5327373/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-150869477/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-27867229/250000000) := imul_px (-150869477/1250000000) (-27867229/250000000) hp6 hc6 (by norm_num)
  have hi6 : (1728076317/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3574407301/10000000000) := imul_nn (1728076317/5000000000) (3574407301/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3966437819/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8140272787/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1340611377/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5494041713/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (1071143/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1080793/524288) := imul_nn (1071143/524288) (1080793/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4203/2048) (4825/524288) (by norm_num) hx7
  have hc7 : (-1178053581/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-284305131/625000000) := cos_encl2 _ (4203/2048) (isub (-1178053581/2500000000) (-284305131/625000000) (imul_py (-2315323129/5000000000) (-2315225081/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-40784033/5000000000) (40784033/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2205063553/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8905860827/10000000000) := sin_encl2 _ (4203/2048) (iadd (2205063553/2500000000) (8905860827/10000000000) (imul_nn (2215717463/2500000000) (8863245187/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1065391/250000000) (1065391/250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1625781767/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1522428359/10000000000) := imul_px (-1625781767/10000000000) (-1522428359/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (73799479/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3072650171/10000000000) := imul_nn (73799479/250000000) (3072650171/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14239969509/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2951623443/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3050220149/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25048817023/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8 : (2289475/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2310333/1048576) := imul_nn (2289475/1048576) (2310333/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1123/512) (10429/1048576) (by norm_num) hx8
  have hc8 : (-5911991503/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2875052637/5000000000) := cos_encl2 _ (1123/512) (isub (-5911991503/10000000000) (-2875052637/5000000000) (imul_py (-1166238519/2000000000) (-2915452091/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20199727/2500000000) (20199727/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8065467549/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (51136637/62500000) := sin_encl2 _ (1123/512) (iadd (8065467549/10000000000) (51136637/62500000) (imul_nn (812346383/1000000000) (8123865639/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-57996281/10000000000) (57996281/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-23700999/125000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-892601269/5000000000) := imul_px (-23700999/125000000) (-892601269/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1252019959/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2624067387/10000000000) := imul_nn (1252019959/5000000000) (2624067387/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12343889589/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12972914677/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2690580111/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2767288441/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1469587991/2500000000) (-1080090339/2000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (5650218233/2000000000) (14657980961/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-23700999/15625000) (-892601269/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7204099841/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9633889923/10000000000) := iadd (7204099841/10000000000) (9633889923/10000000000) (iadd (22372739201/10000000000) (23915510227/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3240271017/2500000000) (6871590743/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12539275749/10000000000) (-2354257597/2000000000) hM hI8 (by norm_num)
  have f3 := icmul (1252019959/625000000) (2624067387/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3739832957/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6250137891/10000000000) := isub (3739832957/10000000000) (6250137891/10000000000) (isub (24732372053/10000000000) (5256491447/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7204099841/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3739832957/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (9/16) (339/320) (5380749/16777216) (7204099841/10000000000) (3739832957/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (339/320) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (339/320) ≤ t ∧ t ≤ (171/160) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (192493/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (194323/262144) := imul_nn (192493/262144) (194323/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1511/2048) (915/262144) (by norm_num) hx2
  have hc2 : (3688012767/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7423028059/10000000000) := cos_encl2 _ (1511/2048) (isub (3688012767/5000000000) (7423028059/10000000000) (imul_nn (3699752129/5000000000) (1479909867/2000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-5869681/2500000000) (5869681/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1675173939/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6752392219/10000000000) := sin_encl2 _ (1511/2048) (iadd (1675173939/2500000000) (6752392219/10000000000) (imul_nn (6726523499/10000000000) (1681641119/2500000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-25827743/10000000000) (25827743/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (998902093/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5081072727/10000000000) := imul_nn (998902093/2000000000) (5081072727/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4537226033/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (462202159/1000000000) := imul_nn (4537226033/10000000000) (462202159/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2998902093/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15081072727/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4537226033/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (462202159/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (1220279/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1231177/1048576) := imul_nn (1220279/1048576) (1231177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1197/1024) (5449/1048576) (by norm_num) hx3
  have hc3 : (3863346849/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (791810353/2000000000) := cos_encl2 _ (1197/1024) (isub (3863346849/10000000000) (791810353/2000000000) (imul_nn (3911172901/10000000000) (3911225713/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-11956513/2500000000) (11956513/2500000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4591468373/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9223710941/10000000000) := sin_encl2 _ (1197/1024) (iadd (4591468373/5000000000) (9223710941/10000000000) (imul_nn (920326171/1000000000) (9203385977/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-5081241/2500000000) (5081241/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2082489847/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2171029007/10000000000) := imul_nn (2082489847/10000000000) (2171029007/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4949949691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6322519/12500000) := imul_nn (4949949691/10000000000) (6322519/12500000) hp3 hs3 (by norm_num)
  have hS3 : (2134625039/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8626050867/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2371793931/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (968003679/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4 : (1539931/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1553573/1048576) := imul_nn (1539931/1048576) (1553573/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3021/2048) (6821/1048576) (by norm_num) hx4
  have hc4 : (890753957/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1020279137/10000000000) := cos_encl2 _ (3021/2048) (isub (890753957/10000000000) (1020279137/10000000000) (imul_nn (477753219/5000000000) (1866263/19531250) pt38.1 hd4.1 (by norm_num)) (imul_px (-64752481/10000000000) (64752481/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9947817437/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (622528717/625000000) := sin_encl2 _ (3021/2048) (iadd (9947817437/10000000000) (622528717/625000000) (imul_nn (199080663/200000000) (9954243759/10000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-6215713/10000000000) (6215713/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (408412359/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (119510917/2500000000) := imul_nn (408412359/10000000000) (119510917/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4561092951/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (933378799/2000000000) := imul_nn (4561092951/10000000000) (933378799/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17485412671/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8865072701/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (561930747/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2869386157/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5 : (893763/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (901821/524288) := imul_nn (893763/524288) (901821/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3507/2048) (4029/524288) (by norm_num) hx5
  have hc5 : (-743705131/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-667606409/5000000000) := cos_encl2 _ (3507/2048) (isub (-743705131/5000000000) (-667606409/5000000000) (imul_py (-1411332377/10000000000) (-1411290703/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-15215577/2000000000) (15215577/2000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (988876811/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1238843973/1250000000) := sin_encl2 _ (3507/2048) (iadd (988876811/1000000000) (1238843973/1250000000) (imul_nn (9899613787/10000000000) (9899906107/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-10845677/10000000000) (10845677/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-30842651/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-269991247/5000000000) := imul_px (-30842651/500000000) (-269991247/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (79983679/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1027537143/2500000000) := imul_nn (79983679/200000000) (1027537143/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (16868559651/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4297540727/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (144379621/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18457079357/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (1990349/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2008371/1048576) := imul_nn (1990349/1048576) (2008371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3905/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-675543593/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-401916577/1250000000) := cos_encl2 _ (3905/2048) (isub (-675543593/2000000000) (-401916577/1250000000) (imul_py (-1648293077/5000000000) (-3296464427/10000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-81131811/10000000000) (81131811/10000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2353081009/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9469331461/10000000000) := sin_encl2 _ (3905/2048) (iadd (2353081009/2500000000) (9469331461/10000000000) (imul_nn (1888130689/2000000000) (2360250513/2500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-28329409/10000000000) (28329409/10000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-126786227/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-586794001/5000000000) := imul_px (-126786227/1000000000) (-586794001/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1717736839/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (55537719/156250000) := imul_nn (1717736839/5000000000) (55537719/156250000) hp6 hs6 (by norm_num)
  have hS6 : (15600697381/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8008287453/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21482926303/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22011493373/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (2161585/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2181199/1048576) := imul_nn (2161585/1048576) (2181199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4241/2048) (9807/1048576) (by norm_num) hx7
  have hc7 : (-4876371803/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4712007467/10000000000) := cos_encl2 _ (4241/2048) (isub (-4876371803/10000000000) (-4712007467/10000000000) (imul_py (-2397147239/5000000000) (-599260599/1250000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-3283093/400000000) (3283093/400000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8730580919/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4410321893/5000000000) := sin_encl2 _ (4241/2048) (iadd (8730580919/10000000000) (4410321893/5000000000) (imul_nn (8775420441/10000000000) (1096975533/1250000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-22419761/5000000000) (22419761/5000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-84120923/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1577023463/10000000000) := imul_px (-84120923/500000000) (-1577023463/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (584393427/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (608649813/2000000000) := imul_nn (584393427/2000000000) (608649813/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (13918278921/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14439551443/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12202446719/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12527371219/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8 : (577479/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (582713/262144) := imul_nn (577479/262144) (582713/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1133/512) (2617/262144) (by norm_num) hx8
  have hc8 : (-6068688271/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1477123117/2500000000) := cos_encl2 _ (1133/512) (isub (-6068688271/10000000000) (-1477123117/2500000000) (imul_py (-2994369791/5000000000) (-5988441157/10000000000) pt42.1 hd8.1 (by norm_num)) (imul_px (-79948689/10000000000) (79948689/10000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7948247913/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8068218909/10000000000) := sin_encl2 _ (1133/512) (iadd (7948247913/10000000000) (8068218909/10000000000) (imul_nn (8008033877/10000000000) (1601686589/2000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-14946491/2500000000) (14946491/2500000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1946335337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1834376111/10000000000) := imul_px (-1946335337/10000000000) (-1834376111/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2467647403/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (258762007/1000000000) := imul_nn (2467647403/10000000000) (258762007/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (374123237/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3151293833/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26872540841/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6910590627/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp63 rp64 h1 h2
  have hx9 : (1220279/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1231177/524288) := imul_nn (1220279/524288) (1231177/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1197/512) (5449/524288) (by norm_num) hx9
  have hc9 : (-7015286079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1716316111/2500000000) := cos_encl2 _ (1197/512) (isub (-7015286079/10000000000) (-1716316111/2500000000) (imul_py (-1388092537/2000000000) (-3470043919/5000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-37411697/5000000000) (37411697/5000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (890847741/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1454287439/2000000000) := sin_encl2 _ (1197/512) (iadd (890847741/1250000000) (1454287439/2000000000) (imul_nn (1799728787/2500000000) (287972159/400000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-3606661/500000000) (3606661/500000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1054785717/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1994782743/10000000000) := imul_px (-1054785717/5000000000) (-1994782743/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2070769701/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (218659881/1000000000) := imul_nn (2070769701/10000000000) (218659881/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (197247443/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10610392589/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14471655271/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14914480659/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp65 rp66 h1 h2
  have hx10 : (79931/32768) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (80645/32768) := imul_nn (79931/32768) (80645/32768) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2509/1024) (357/32768) (by norm_num) hx10
  have hc10 : (-7773024669/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3816817097/5000000000) := cos_encl2 _ (2509/1024) (isub (-7773024669/10000000000) (-3816817097/5000000000) (imul_py (-1925889507/2500000000) (-1540620167/2000000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-69466641/10000000000) (69466641/10000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3145917797/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6460071077/10000000000) := sin_encl2 _ (2509/1024) (iadd (3145917797/5000000000) (6460071077/10000000000) (imul_nn (6375764129/10000000000) (3188071271/5000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-16785707/2000000000) (16785707/2000000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-55163939/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-418081623/2000000000) := imul_px (-55163939/250000000) (-418081623/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1722967573/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1833844517/10000000000) := imul_nn (1722967573/10000000000) (1833844517/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (765581459/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4259992237/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6133255623/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6332561167/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-772123593/2000000000) (-3349418883/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (16243544189/5000000000) (33839623737/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-55163939/25000000) (-418081623/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6560894813/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1198265463/1250000000) := iadd (6560894813/10000000000) (1198265463/1250000000) (iadd (28626470413/10000000000) (15245102427/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8110378581/10000000000) (9105733407/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-7173604447/5000000000) (-536659867/400000000) hM hI10 (by norm_num)
  have f3 := icmul (1722967573/1000000000) (1833844517/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1594215043/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6223266571/10000000000) := isub (1594215043/5000000000) (6223266571/10000000000) (isub (2690859407/1250000000) (23452942301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6560894813/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1594215043/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (35/64) (9/16) (171/160) (4762611/16777216) (6560894813/10000000000) (1594215043/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/20) ≤ t) (h4 : t ≤ (171/160)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (339/320) with g2 | g2
    · 
      rcases le_total σ (69/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (69/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (339/320) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (21/20) ≤ |s.im| → |s.im| ≤ (171/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c44
end EM

#print axioms EM.RB_T120_c44.zeta_ne_zero_rect
