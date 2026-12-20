import Mathlib
namespace EM
open Complex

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

end EM

namespace DENS
open Complex

theorem osc_bound (a T : ℝ) (ha : a ≠ 0) :
    ‖∫ t in (0:ℝ)..T, Complex.exp ((a * I) * t)‖ ≤ 2 / |a| := by
  have hc : (a:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ha) I_ne_zero
  rw [integral_exp_mul_complex hc]
  rw [norm_div]
  have h1 : ‖Complex.exp ((a * I) * T) - Complex.exp ((a * I) * (0:ℝ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp ((a * I) * T)‖ + ‖Complex.exp ((a * I) * (0:ℝ))‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show ((a:ℂ) * I) * (T:ℂ) = ((a*T : ℝ) : ℂ) * I by push_cast; ring,
            show ((a:ℂ) * I) * ((0:ℝ):ℂ) = ((0 : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h2 : ‖(a:ℂ) * I‖ = |a| := by simp
  rw [h2]
  have : 0 < |a| := abs_pos.2 ha
  exact div_le_div_of_nonneg_right h1 this.le

theorem osc_zero (T : ℝ) :
    ∫ t in (0:ℝ)..T, Complex.exp (((0:ℝ) * I) * t) = T := by
  simp

/-- Mean value of a Dirichlet-type polynomial S(t) = sum c_n e^{i lam_n t}. -/
noncomputable def S (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, c n * Complex.exp (((lam n : ℝ) * I) * t)

theorem S_mul_conj (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) (t : ℝ) :
    S N c lam t * (starRingEnd ℂ) (S N c lam t) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t) := by
  unfold S
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  rw [map_mul, ← Complex.exp_conj]
  have : (starRingEnd ℂ) (((lam n : ℝ) : ℂ) * I * (t:ℂ)) = -(((lam n : ℝ) : ℂ) * I * (t:ℂ)) := by
    simp [Complex.conj_ofReal]
  rw [this]
  have e : Complex.exp ((((lam m - lam n : ℝ)) * I) * t)
      = Complex.exp (((lam m : ℝ) * I) * t) * Complex.exp (-(((lam n : ℝ) : ℂ) * I * (t:ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

theorem S_cont (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) : Continuous (S N c lam) := by
  unfold S; fun_prop

theorem mean_value_dirpoly (N : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ)
    (hinj : ∀ m n, m ≠ n → lam m ≠ lam n) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 ≤
      T * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (if m = n then 0 else 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n|) := by
  have hreal : ∀ t, ((‖S N c lam t‖ ^ 2 : ℝ) : ℂ) = S N c lam t * (starRingEnd ℂ) (S N c lam t) := by
    intro t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hI : ((∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (c m * (starRingEnd ℂ) (c n)) *
          ∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hreal, S_mul_conj]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        exact intervalIntegral.integral_const_mul _ _
      · intro n _; exact (by fun_prop : Continuous fun t : ℝ => (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t)).intervalIntegrable _ _
    · intro m _
      exact (by fun_prop : Continuous fun t : ℝ => ∑ n ∈ Finset.range N, (c m * (starRingEnd ℂ) (c n)) * Complex.exp ((((lam m - lam n : ℝ)) * I) * t)).intervalIntegrable _ _
  have hle : (∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2) ≤ ‖((∫ t in (0:ℝ)..T, ‖S N c lam t‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact le_abs_self _
  refine hle.trans ?_
  rw [hI]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ m ∈ Finset.range N,
      ‖∑ n ∈ Finset.range N, (c m * (starRingEnd ℂ) (c n)) *
          ∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t)‖ ≤
      T * ‖c m‖ ^ 2 + ∑ n ∈ Finset.range N,
        (if m = n then 0 else 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n|) := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    simp only [if_pos rfl, zero_add]
    gcongr ?_ + ?_
    · rw [sub_self, norm_mul, osc_zero, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hT]; ring_nf; rfl
    · simp only [if_true, ite_true, zero_add]
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hmn : m ≠ n := (Finset.ne_of_mem_erase hn).symm
      rw [if_neg hmn, norm_mul, norm_mul, Complex.norm_conj]
      have hd : lam m - lam n ≠ 0 := sub_ne_zero.2 (hinj m n hmn)
      have := osc_bound (lam m - lam n) T hd
      calc ‖c m‖ * ‖c n‖ * ‖∫ t in (0:ℝ)..T, Complex.exp ((((lam m - lam n : ℝ)) * I) * t)‖
          ≤ ‖c m‖ * ‖c n‖ * (2 / |lam m - lam n|) := by gcongr
        _ = 2 * ‖c m‖ * ‖c n‖ / |lam m - lam n| := by ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]

end DENS

namespace DENS2
open Finset

theorem pt (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (a b N : ℝ) (ha : 1 ≤ a) (hab : a < b) (hbN : b ≤ N) :
    2 * a ^ (-σ) * b ^ (-σ) / |Real.log a - Real.log b| ≤ 2 * N ^ (1 - σ) * a ^ (-σ) / (b - a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hba : 0 < b - a := by linarith
  have hlog : (b - a) / b ≤ Real.log b - Real.log a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    calc (b - a) / b = 1 - (b / a)⁻¹ := by field_simp
      _ ≤ _ := this
  have hpos : 0 < (b - a) / b := by positivity
  have hlp : 0 < Real.log b - Real.log a := lt_of_lt_of_le hpos hlog
  have habs : |Real.log a - Real.log b| = Real.log b - Real.log a := by
    rw [abs_sub_comm]; exact abs_of_pos hlp
  rw [habs, div_le_div_iff₀ hlp hba]
  have hb1 : b ^ (-σ) * b = b ^ (1 - σ) := by
    rw [Real.rpow_sub hb0, Real.rpow_one, Real.rpow_neg hb0.le]; field_simp
  have hbN' : b ^ (1 - σ) ≤ N ^ (1 - σ) := Real.rpow_le_rpow hb0.le hbN (by linarith)
  have e : b ^ (-σ) * (b - a) = b ^ (1 - σ) * ((b - a) / b) := by
    rw [← hb1]; field_simp
  have hA : 0 ≤ a ^ (-σ) := by positivity
  have hN0 : 0 ≤ N ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
  calc 2 * a ^ (-σ) * b ^ (-σ) * (b - a) = 2 * a ^ (-σ) * (b ^ (1 - σ) * ((b - a) / b)) := by
        rw [← e]; ring
    _ ≤ 2 * a ^ (-σ) * (N ^ (1 - σ) * (Real.log b - Real.log a)) := by
        gcongr
    _ = _ := by ring

noncomputable def h (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ)

lemma h_nonneg (k : ℕ) : 0 ≤ h k := by unfold h; split_ifs <;> positivity

noncomputable def od (σ : ℝ) (m n : ℕ) : ℝ :=
  if m = n then 0 else
    2 * ((m : ℝ) + 1) ^ (-σ) * ((n : ℝ) + 1) ^ (-σ) / |Real.log ((m : ℝ) + 1) - Real.log ((n : ℝ) + 1)|

lemma od_le (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N m n : ℕ) (hm : m < N) (hn : n < N) :
    od σ m n ≤ 2 * (N : ℝ) ^ (1 - σ) * (((m : ℝ) + 1) ^ (-σ) + ((n : ℝ) + 1) ^ (-σ)) *
      (h (n - m) + h (m - n)) := by
  have hA : 0 ≤ ((m : ℝ) + 1) ^ (-σ) := by positivity
  have hB : 0 ≤ ((n : ℝ) + 1) ^ (-σ) := by positivity
  have hK : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  have h1 := h_nonneg (n - m)
  have h2 := h_nonneg (m - n)
  unfold od
  split_ifs with hmn
  · positivity
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have p := pt σ hσ0 hσ1 ((m:ℝ)+1) ((n:ℝ)+1) N (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      (by exact_mod_cast Nat.add_lt_add_right hlt 1) (by exact_mod_cast hn)
    have hh : h (n - m) = 1 / (((n:ℝ)+1) - ((m:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hlt.le]; ring_nf
    have hz : h (m - n) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, add_zero]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) / (((n:ℝ)+1) - ((m:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) * h (n - m) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith
  · have p := pt σ hσ0 hσ1 ((n:ℝ)+1) ((m:ℝ)+1) N (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (by exact_mod_cast Nat.add_lt_add_right hgt 1) (by exact_mod_cast hm)
    have hh : h (m - n) = 1 / (((m:ℝ)+1) - ((n:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hgt.le]; ring_nf
    have hz : h (n - m) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, zero_add, abs_sub_comm, mul_right_comm 2 (((m:ℝ)+1) ^ (-σ))]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) / (((m:ℝ)+1) - ((n:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) * h (m - n) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith

lemma hsum1 (m N : ℕ) : ∑ n ∈ range N, h (n - m) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (n - m)) (p := fun n => m < n)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show n - m = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => n - m) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

lemma hsum2 (m N : ℕ) (hm : m < N) : ∑ n ∈ range N, h (m - n) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (m - n)) (p := fun n => n < m)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show m - n = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => m - n) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

/-- Off-diagonal bound for c_n = (n+1)^(-σ), lam_n = -log(n+1), 0 ≤ σ ≤ 1. -/
theorem offdiag_bound (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N : ℕ) :
    ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ)) * (∑ k ∈ range N, h k) := by
  set A : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (-σ) with hAdef
  set g : ℕ → ℕ → ℝ := fun m n => h (n - m) + h (m - n) with hg
  set K : ℝ := 2 * (N : ℝ) ^ (1 - σ) with hK
  set H : ℝ := ∑ k ∈ range N, h k with hH
  have step1 : ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n := by
    apply Finset.sum_le_sum; intro m hm; apply Finset.sum_le_sum; intro n hn
    simp only [Finset.mem_range] at hm hn
    exact od_le σ hσ0 hσ1 N m n hm hn
  have split : ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n +
      ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; ring
  have sym : ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro n _; simp only [hg]; ring
  have hK0 : 0 ≤ K := by positivity
  have inner : ∀ m ∈ range N, ∑ n ∈ range N, K * A m * g m n ≤ K * A m * (2 * H) := by
    intro m hm
    rw [← Finset.mul_sum]
    have hA0 : 0 ≤ A m := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [hg, Finset.sum_add_distrib]
    have := hsum1 m N
    have := hsum2 m N (Finset.mem_range.1 hm)
    linarith
  calc _ ≤ _ := step1
    _ = _ := split
    _ = 2 * ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by rw [sym]; ring
    _ ≤ 2 * ∑ m ∈ range N, K * A m * (2 * H) := by gcongr with m hm; exact inner m hm
    _ = 8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, A m) * H := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hK]; ring

end DENS2

namespace DENS3
open Finset

theorem sum_rpow_le (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ < 1) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) ≤ ((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1 := by
  set f : ℝ → ℝ := fun x => (x + 1) ^ (-σ) with hf
  have hnn : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ (-σ) := fun m => by positivity
  have s1 : ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) ≤ ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-σ) := by
    rw [Finset.sum_range_succ]; linarith [hnn N]
  have s2 : ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-σ) =
      ∑ i ∈ range N, f (0 + ((i + 1 : ℕ) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']; simp [hf]
  have anti : AntitoneOn f (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have s3 := anti.sum_le_integral
  have hint : ∫ x in (0:ℝ)..(0 + (N:ℝ)), f x = (((N:ℝ) + 1) ^ (1 - σ) - 1) / (1 - σ) := by
    simp only [hf, zero_add]
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-σ)) (1:ℝ), zero_add,
      integral_rpow (Or.inl (by linarith))]
    rw [show -σ + 1 = 1 - σ by ring, Real.one_rpow]
  rw [hint] at s3
  have : (((N:ℝ) + 1) ^ (1 - σ) - 1) / (1 - σ) ≤ ((N:ℝ) + 1) ^ (1 - σ) / (1 - σ) := by
    apply div_le_div_of_nonneg_right _ (by linarith); linarith
  linarith

theorem hsum_le_log (N : ℕ) : ∑ k ∈ range N, DENS2.h k ≤ 1 + Real.log N := by
  have s1 : ∑ k ∈ range N, DENS2.h k ≤ ∑ k ∈ range (N + 1), DENS2.h k := by
    rw [Finset.sum_range_succ]; linarith [DENS2.h_nonneg N]
  have s2 : ∑ k ∈ range (N + 1), DENS2.h k = ((harmonic N : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ', harmonic]
    simp [DENS2.h]
  have s3 := harmonic_le_one_add_log N
  linarith

/-- The Dirichlet polynomial sum_{n<N} (n+1)^(-σ-it): explicit mean-value bound, 0 ≤ σ < 1. -/
theorem mean_value_zeta_poly (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ < 1) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T,
        ‖DENS.S N (fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ)) (fun n => -Real.log ((n:ℝ) + 1)) t‖ ^ 2 ≤
      T * ∑ n ∈ range N, (((n:ℝ) + 1) ^ (-σ)) ^ 2 +
      8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N) := by
  have hinj : ∀ m n : ℕ, m ≠ n → -Real.log ((m:ℝ) + 1) ≠ -Real.log ((n:ℝ) + 1) := by
    intro m n hmn heq
    apply hmn
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity : (0:ℝ) < (m:ℝ)+1))
      (Set.mem_Ioi.2 (by positivity : (0:ℝ) < (n:ℝ)+1)) (neg_inj.1 heq)
    exact_mod_cast (add_right_cancel this)
  have mv := DENS.mean_value_dirpoly N (fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ))
    (fun n => -Real.log ((n:ℝ) + 1)) hinj T hT
  have hn : ∀ n : ℕ, ‖((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ)‖ = ((n:ℝ) + 1) ^ (-σ) := by
    intro n; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [hn] at mv
  have hod : ∀ m n : ℕ, (if m = n then (0:ℝ) else 2 * ((m:ℝ) + 1) ^ (-σ) * ((n:ℝ) + 1) ^ (-σ) /
      |-Real.log ((m:ℝ) + 1) - -Real.log ((n:ℝ) + 1)|) = DENS2.od σ m n := by
    intro m n; unfold DENS2.od
    rw [show -Real.log ((m:ℝ) + 1) - -Real.log ((n:ℝ) + 1) =
      -(Real.log ((m:ℝ) + 1) - Real.log ((n:ℝ) + 1)) by ring, abs_neg]
  simp only [hod] at mv
  have ob := DENS2.offdiag_bound σ h0 h1.le N
  have sr := sum_rpow_le σ h0 h1 N
  have hl := hsum_le_log N
  have hK : 0 ≤ (N:ℝ) ^ (1 - σ) := by positivity
  have hS0 : 0 ≤ ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ) := Finset.sum_nonneg (fun m _ => by positivity)
  have hH0 : 0 ≤ ∑ k ∈ range N, DENS2.h k := Finset.sum_nonneg (fun k _ => DENS2.h_nonneg k)
  have : 8 * (N:ℝ) ^ (1 - σ) * (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ)) * (∑ k ∈ range N, DENS2.h k) ≤
      8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N) := by
    gcongr
  linarith

end DENS3

namespace DENS4
open Complex

theorem em_approx (N : ℕ) (hN : 1 ≤ N) (σ t : ℝ) (h0 : 0 < σ) (ht : 1 ≤ t) :
    ‖riemannZeta ((σ:ℂ) + t * I) - ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ:ℂ) + t * I)‖ ≤
      (N:ℝ) ^ (1 - σ) / t + ‖(σ:ℂ) + t * I‖ * (N:ℝ) ^ (-σ) / σ := by
  set s : ℂ := (σ:ℂ) + t * I with hs
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [him] at this; simp at this; linarith
  have h0' : 0 < s.re := by rw [hre]; exact h0
  rw [EM.zeta_euler_maclaurin N hN s h0' hs1]
  have tb := EM.emTail_bound N hN s h0' hs1
  unfold EM.emTail at tb
  rw [hre] at tb
  have e : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, EM.emD ((N:ℝ) + k) s - ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s
      = (N : ℂ) ^ (1 - s) / (s - 1) - ∑' k : ℕ, EM.emD ((N:ℝ) + k) s := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hNpos : 0 < N := by omega
  have hcp : ‖(N : ℂ) ^ (1 - s)‖ = (N:ℝ) ^ (1 - σ) := by
    rw [Complex.norm_natCast_cpow_of_pos hNpos]; simp [hre]
  have hden : t ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp [him] at this
    rw [abs_of_pos (by linarith)] at this; exact this
  have hfirst : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ (N:ℝ) ^ (1 - σ) / t := by
    rw [norm_div, hcp]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden
  linarith

end DENS4

namespace DENS5
open Complex Finset

theorem bridge (N : ℕ) (σ t : ℝ) :
    DENS.S N (fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ)) (fun n => -Real.log ((n:ℝ) + 1)) t =
      ∑ n ∈ range N, 1 / ((n : ℂ) + 1) ^ ((σ:ℂ) + t * I) := by
  unfold DENS.S
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only
  have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hc : ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, one_div, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le,
    Real.rpow_def_of_pos hp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem sq_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem zeta_line_cont (σ : ℝ) (h1 : σ < 1) :
    Continuous (fun t : ℝ => riemannZeta ((σ:ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : (σ:ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hf : Continuous fun t : ℝ => (σ:ℂ) + t * I := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ:ℂ) + t * I)
    (differentiableAt_riemannZeta hne).continuousAt hf.continuousAt

theorem sum_rpow_conv (p : ℝ) (hp : 1 < p) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-p) ≤ 1 + 1 / (p - 1) := by
  set f : ℝ → ℝ := fun x => (x + 1) ^ (-p) with hf
  have hnn : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ (-p) := fun m => by positivity
  have s1 : ∑ m ∈ range N, ((m : ℝ) + 1) ^ (-p) ≤ ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-p) := by
    rw [Finset.sum_range_succ]; linarith [hnn N]
  have s2 : ∑ m ∈ range (N + 1), ((m : ℝ) + 1) ^ (-p) =
      ∑ i ∈ range N, f (0 + ((i + 1 : ℕ) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']; simp [hf]
  have anti : AntitoneOn f (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have s3 := anti.sum_le_integral
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hint : ∫ x in (0:ℝ)..(0 + (N:ℝ)), f x = (((N:ℝ) + 1) ^ (-p + 1) - 1) / (-p + 1) := by
    simp only [hf, zero_add]
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-p)) (1:ℝ), zero_add,
      integral_rpow (Or.inr ⟨by intro h; linarith, by
        rw [Set.mem_uIcc]; push_neg; constructor <;> intro h <;> linarith⟩)]
    rw [Real.one_rpow]
  rw [hint] at s3
  have hx : 0 ≤ ((N:ℝ) + 1) ^ (-p + 1) := by positivity
  have e : (((N:ℝ) + 1) ^ (-p + 1) - 1) / (-p + 1) = (1 - ((N:ℝ) + 1) ^ (-p + 1)) / (p - 1) := by
    rw [← neg_sub (1:ℝ), show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]
  have : (1 - ((N:ℝ) + 1) ^ (-p + 1)) / (p - 1) ≤ 1 / (p - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

theorem inv_sq_int (T : ℝ) (hT : 1 ≤ T) : ∫ t in (1:ℝ)..T, t ^ (-2:ℝ) ≤ 1 := by
  rw [integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.mem_uIcc]; push_neg; constructor <;> intro h <;> linarith⟩)]
  rw [show (-2:ℝ) + 1 = -1 by norm_num, Real.one_rpow, div_neg, div_one]
  linarith [Real.rpow_nonneg (show (0:ℝ) ≤ T by linarith) (-1)]

end DENS5

namespace DENS6
open Complex Finset

theorem zeta_ms_explicit (σ : ℝ) (hσ : 1/2 < σ) (h1 : σ < 1) (N : ℕ) (hN : 1 ≤ N)
    (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1:ℝ)..T, ‖riemannZeta ((σ:ℂ) + t * I)‖ ^ 2 ≤
      2 * (T * (1 + 1 / (2 * σ - 1)) +
        8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N)) +
      4 * ((N:ℝ) ^ (1 - σ)) ^ 2 + 4 * ((1 + T) * (N:ℝ) ^ (-σ) / σ) ^ 2 * (T - 1) := by
  have hσ0 : 0 < σ := by linarith
  set c : ℕ → ℂ := fun n => ((((n:ℝ) + 1) ^ (-σ) : ℝ) : ℂ) with hc
  set lam : ℕ → ℝ := fun n => -Real.log ((n:ℝ) + 1) with hlam
  set A : ℝ := (N:ℝ) ^ (1 - σ) with hA
  set B : ℝ := (1 + T) * (N:ℝ) ^ (-σ) / σ with hB
  set P : ℝ → ℝ := fun t => ‖DENS.S N c lam t‖ ^ 2 with hP
  have hPc : Continuous P := (DENS.S_cont N c lam).norm.pow 2
  have hB0 : 0 ≤ B := by positivity
  -- pointwise bound
  have pw : ∀ t ∈ Set.Icc (1:ℝ) T,
      ‖riemannZeta ((σ:ℂ) + t * I)‖ ^ 2 ≤ 2 * P t + 4 * A ^ 2 * t ^ (-2:ℝ) + 4 * B ^ 2 := by
    intro t ht
    obtain ⟨ht1, htT⟩ := ht
    have ht0 : 0 < t := by linarith
    have em := DENS4.em_approx N hN σ t hσ0 ht1
    rw [← DENS5.bridge N σ t] at em
    have hs : ‖(σ:ℂ) + t * I‖ ≤ 1 + T := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      linarith
    have hE : ‖riemannZeta ((σ:ℂ) + t * I) - DENS.S N c lam t‖ ≤ A / t + B := by
      refine em.trans ?_
      have : ‖(σ:ℂ) + t * I‖ * (N:ℝ) ^ (-σ) / σ ≤ B := by
        rw [hB]; gcongr
      linarith
    have hsplit := DENS5.sq_add_le (DENS.S N c lam t) (riemannZeta ((σ:ℂ) + t * I) - DENS.S N c lam t)
    rw [add_sub_cancel] at hsplit
    have hE2 : ‖riemannZeta ((σ:ℂ) + t * I) - DENS.S N c lam t‖ ^ 2 ≤ 2 * (A / t) ^ 2 + 2 * B ^ 2 := by
      have h0 : 0 ≤ A / t := by positivity
      have := pow_le_pow_left₀ (norm_nonneg _) hE 2
      nlinarith [sq_nonneg (A / t - B)]
    have hrp : (A / t) ^ 2 = A ^ 2 * t ^ (-2:ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]; field_simp
    rw [hrp] at hE2
    simp only [hP]
    linarith
  have hZc : Continuous fun t : ℝ => ‖riemannZeta ((σ:ℂ) + t * I)‖ ^ 2 :=
    (DENS5.zeta_line_cont σ h1).norm.pow 2
  have hrpc : ContinuousOn (fun t : ℝ => t ^ (-2:ℝ)) (Set.uIcc 1 T) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx; rw [Set.uIcc_of_le hT] at hx; left; exact (by linarith [hx.1] : (0:ℝ) < x).ne'
  have i1 : IntervalIntegrable (fun t => 2 * P t) MeasureTheory.volume 1 T :=
    (continuous_const.mul hPc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 4 * A ^ 2 * t ^ (-2:ℝ)) MeasureTheory.volume 1 T :=
    (continuousOn_const.mul hrpc).intervalIntegrable
  have i3 : IntervalIntegrable (fun _ : ℝ => 4 * B ^ 2) MeasureTheory.volume 1 T :=
    intervalIntegrable_const
  have mono := intervalIntegral.integral_mono_on hT (hZc.intervalIntegrable _ _) ((i1.add i2).add i3) pw
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at mono
  -- polynomial part
  have adj := intervalIntegral.integral_add_adjacent_intervals
    (hPc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hPc.intervalIntegrable (μ := MeasureTheory.volume) 1 T)
  have n01 : 0 ≤ ∫ t in (0:ℝ)..1, P t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by simp only [hP]; positivity)
  have mv := DENS3.mean_value_zeta_poly σ hσ0.le h1 N T (by linarith)
  have hsq : ∀ n : ℕ, (((n:ℝ) + 1) ^ (-σ)) ^ 2 = ((n:ℝ) + 1) ^ (-(2 * σ)) := by
    intro n; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  simp only [hsq] at mv
  have conv := DENS5.sum_rpow_conv (2 * σ) (by linarith) N
  have hT0 : 0 ≤ T := by linarith
  have tconv := mul_le_mul_of_nonneg_left conv hT0
  have iv := DENS5.inv_sq_int T hT
  have hA2 : 0 ≤ 4 * A ^ 2 := by positivity
  have ivm := mul_le_mul_of_nonneg_left iv hA2
  have hPmv : ∫ t in (0:ℝ)..T, P t ≤ T * ∑ n ∈ range N, ((n:ℝ) + 1) ^ (-(2 * σ)) +
      8 * (N:ℝ) ^ (1 - σ) * (((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1) * (1 + Real.log N) := mv
  linarith

end DENS6

-- @@PRELUDE_END
namespace DENS7
open Complex

/-- Mean square of zeta on vertical lines: for 3/4 < σ < 1, ∫_1^T |ζ(σ+it)|^2 dt ≤ C(σ) T. -/
theorem zeta_mean_square (σ : ℝ) (hσ : 3/4 < σ) (h1 : σ < 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∫ t in (1:ℝ)..T, ‖riemannZeta ((σ:ℂ) + t * I)‖ ^ 2 ≤ C * T := by
  set ε : ℝ := 4 * σ - 3 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hσ0 : 0 < σ := by linarith
  have h1σ : 0 < 1 - σ := by linarith
  set K : ℝ := 3 / (1 - σ) + 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * (1 + 1 / (2 * σ - 1)) + 64 * K + 64 * K / ε + 16 + 4 * (2 / σ) ^ 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT2 : (1:ℝ) ≤ T ^ 2 := by nlinarith
  have hNlo : T ^ 2 ≤ ((⌈T ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hNhi : ((⌈T ^ 2⌉₊ : ℕ) : ℝ) < T ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ ⌈T ^ 2⌉₊ := by
    have : (1:ℝ) ≤ ((⌈T ^ 2⌉₊ : ℕ) : ℝ) := le_trans hT2 hNlo
    exact_mod_cast this
  have ex := DENS6.zeta_ms_explicit σ (by linarith) h1 ⌈T ^ 2⌉₊ hN1 T hT
  set N : ℕ := ⌈T ^ 2⌉₊ with hNdef
  have hN0 : (0:ℝ) < N := by linarith
  set W : ℝ := T ^ (2 - 2 * σ) with hWdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hT (by linarith)
  have hsq : ∀ r : ℝ, (T ^ 2) ^ r = T ^ (2 * r) := fun r => by
    rw [← Real.rpow_two, ← Real.rpow_mul hT0.le]
  have hWW : W * W = T ^ (4 - 4 * σ) := by
    rw [hWdef, ← Real.rpow_add hT0]; congr 1; ring
  have hWWT : W * W ≤ T := by
    rw [hWW]
    calc T ^ (4 - 4 * σ) ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one T
  have hWWe : W * W * T ^ ε = T := by
    rw [hWW, ← Real.rpow_add hT0, show (4 - 4 * σ) + ε = 1 by rw [hεdef]; ring, Real.rpow_one]
  -- A = N^(1-σ) ≤ 2W
  have hA : (N:ℝ) ^ (1 - σ) ≤ 2 * W := by
    calc (N:ℝ) ^ (1 - σ) ≤ (2 * T ^ 2) ^ (1 - σ) :=
          Real.rpow_le_rpow hN0.le (by linarith) h1σ.le
      _ = (2:ℝ) ^ (1 - σ) * (T ^ 2) ^ (1 - σ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * W := by
          rw [hsq, hWdef, show 2 * (1 - σ) = 2 - 2 * σ by ring]
          have : (2:ℝ) ^ (1 - σ) ≤ 2 := by
            calc (2:ℝ) ^ (1 - σ) ≤ (2:ℝ) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          gcongr
  have hQ : ((N:ℝ) + 1) ^ (1 - σ) ≤ 3 * W := by
    calc ((N:ℝ) + 1) ^ (1 - σ) ≤ (3 * T ^ 2) ^ (1 - σ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) h1σ.le
      _ = (3:ℝ) ^ (1 - σ) * (T ^ 2) ^ (1 - σ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * W := by
          rw [hsq, hWdef, show 2 * (1 - σ) = 2 - 2 * σ by ring]
          have : (3:ℝ) ^ (1 - σ) ≤ 3 := by
            calc (3:ℝ) ^ (1 - σ) ≤ (3:ℝ) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 3 := Real.rpow_one 3
          gcongr
  -- B ≤ 2/σ
  have hB : (1 + T) * (N:ℝ) ^ (-σ) / σ ≤ 2 / σ := by
    have hNs : (N:ℝ) ^ (-σ) ≤ T ^ (2 * -σ) := by
      rw [← hsq]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hNlo (by linarith)
    have hT1 : T * T ^ (2 * -σ) ≤ 1 := by
      calc T * T ^ (2 * -σ) = T ^ (1 + 2 * -σ) := by
            rw [Real.rpow_add hT0, Real.rpow_one]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
    have hp : 0 ≤ T ^ (2 * -σ) := by positivity
    have : (1 + T) * (N:ℝ) ^ (-σ) ≤ 2 := by
      calc (1 + T) * (N:ℝ) ^ (-σ) ≤ (1 + T) * T ^ (2 * -σ) := by gcongr
        _ ≤ 2 := by nlinarith
    exact div_le_div_of_nonneg_right this hσ0.le
  -- log
  have hlog : Real.log N ≤ 1 + 2 * (T ^ ε / ε) := by
    have l1 : Real.log N ≤ Real.log (2 * T ^ 2) := Real.log_le_log hN0 (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l1
    have l2 := Real.log_two_lt_d9
    have l3 := Real.log_le_rpow_div hT0.le hε
    push_cast at l1
    linarith
  have hL0 : 0 ≤ 1 + Real.log N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    linarith
  set A : ℝ := (N:ℝ) ^ (1 - σ) with hAdef
  set X : ℝ := ((N:ℝ) + 1) ^ (1 - σ) / (1 - σ) + 1 with hXdef
  set L : ℝ := 1 + Real.log N with hLdef
  set E : ℝ := T ^ ε / ε with hEdef
  have hA0 : 0 ≤ A := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ W * K := by
    have : ((N:ℝ) + 1) ^ (1 - σ) / (1 - σ) ≤ 3 * W / (1 - σ) :=
      div_le_div_of_nonneg_right hQ h1σ.le
    have e : W * K = 3 * W / (1 - σ) + W := by rw [hKdef]; ring
    rw [hXdef, e]; linarith
  have hL : L ≤ 2 + 2 * E := by rw [hLdef]; linarith
  have prod : A * X * L ≤ (2 * W) * (W * K) * (2 + 2 * E) :=
    mul_le_mul (mul_le_mul hA hX hX0 (by linarith)) hL hL0 (by positivity)
  have h' : W * W * E = T / ε := by rw [hEdef, ← mul_div_assoc, hWWe]
  have hKW : K * (W * W) ≤ K * T := mul_le_mul_of_nonneg_left hWWT hK0
  have b2 : 2 * (8 * A * X * L) ≤ 64 * (K * T) + 64 * K * (T / ε) := by
    calc 2 * (8 * A * X * L) = 16 * (A * X * L) := by ring
      _ ≤ 16 * ((2 * W) * (W * K) * (2 + 2 * E)) := by linarith [prod]
      _ = 64 * (K * (W * W)) + 64 * K * (W * W * E) := by ring
      _ ≤ 64 * (K * T) + 64 * K * (T / ε) := by rw [h']; linarith [hKW]
  have b3 : 4 * A ^ 2 ≤ 16 * T := by
    have := pow_le_pow_left₀ hA0 hA 2
    nlinarith [hWWT]
  have hBdef0 : 0 ≤ (1 + T) * (N:ℝ) ^ (-σ) / σ := by positivity
  have b4 : 4 * ((1 + T) * (N:ℝ) ^ (-σ) / σ) ^ 2 * (T - 1) ≤ 4 * (2 / σ) ^ 2 * T := by
    have hb := pow_le_pow_left₀ hBdef0 hB 2
    have hq : 0 ≤ (2 / σ) ^ 2 := by positivity
    have : ((1 + T) * (N:ℝ) ^ (-σ) / σ) ^ 2 * (T - 1) ≤ (2 / σ) ^ 2 * T :=
      mul_le_mul hb (by linarith) (by linarith) hq
    linarith
  calc _ ≤ _ := ex
    _ ≤ 2 * (T * (1 + 1 / (2 * σ - 1))) + (64 * (K * T) + 64 * K * (T / ε)) + 16 * T +
          4 * (2 / σ) ^ 2 * T := by linarith [b2, b3, b4]
    _ = _ := by ring

end DENS7

#print axioms DENS7.zeta_mean_square
