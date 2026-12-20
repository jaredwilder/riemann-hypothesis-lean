import Mathlib
open Complex

theorem eta_pair_bound (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ (-s) - ((a : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => ((t : ℂ)) ^ (-s)) (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * a ^ (-(s.re + 1))) (a := a) (b := a + 1) ?_ ?_ (a + 1) ⟨by linarith, le_rfl⟩
  · simpa using key
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    have h := (Complex.hasStrictDerivAt_cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.2 htp)).hasDerivAt.comp_ofReal
    exact h.hasDerivWithinAt
  · intro t ht
    have htp : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htp]
    gcongr
    have : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)


noncomputable def etaT (k : ℕ) (s : ℂ) : ℂ :=
  (((2 * k + 1 : ℝ)) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s)

noncomputable def etaP (s : ℂ) : ℂ := ∑' k : ℕ, etaT k s

theorem etaT_bound (s : ℂ) (δ R : ℝ) (hδ : 0 < δ) (hs : δ < s.re) (hR : ‖s‖ < R) (k : ℕ) :
    ‖etaT k s‖ ≤ R * ((k : ℝ) + 1) ^ (-(δ + 1)) := by
  have hk : (0:ℝ) < 2 * k + 1 := by positivity
  have h1 := eta_pair_bound s (by linarith) (2 * k + 1) hk
  unfold etaT
  rw [norm_sub_rev]
  refine h1.trans ?_
  have e1 : (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ (2 * (k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have e2 : (2 * (k:ℝ) + 1) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
  have hp : 0 ≤ (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by positivity
  calc ‖s‖ * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) ≤ R * (2 * (k:ℝ) + 1) ^ (-(s.re + 1)) := by
        gcongr
    _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
        have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
        gcongr; exact e1.trans e2

theorem etaT_summable_bound (δ R : ℝ) (hδ : 0 < δ) :
    Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
  apply Summable.mul_left
  have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
  have := (summable_nat_add_iff 1).2 h
  simpa using this

theorem etaP_differentiableOn : DifferentiableOn ℂ etaP {s : ℂ | 0 < s.re} := by
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩
  have hd : DifferentiableOn ℂ etaP U := by
    apply differentiableOn_tsum_of_summable_norm (etaT_summable_bound δ R (by simp only [δ]; linarith))
    · intro k s _
      unfold etaT
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 := by positivity
          exact_mod_cast this.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          have : (0:ℝ) < 2 * k + 1 + 1 := by positivity
          exact_mod_cast this.ne'))
    · exact hU
    · intro k s hs
      exact etaT_bound s δ R (by simp only [δ]; linarith) hs.1 hs.2 k
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt


theorem etaP_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hs0 : s ≠ 0 := by
    rintro rfl; simp at hs; linarith
  have hf : Summable f := Complex.summable_one_div_nat_cpow.2 hs
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  have heven : ∀ k : ℕ, f (2 * k) = (2:ℂ) ^ (-s) * f k := by
    intro k
    simp only [hfdef]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    simp only [Nat.cast_ofNat, one_div]
    ring
  have hE : Summable (fun k => f (2 * k)) := hf.comp_injective (fun a b h => by simpa using h)
  have hO : Summable (fun k => f (2 * k + 1)) := hf.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd hE hO
  have hEsum : ∑' k, f (2 * k) = (2:ℂ) ^ (-s) * riemannZeta s := by
    rw [hz, ← tsum_mul_left]
    exact tsum_congr heven
  have hf0 : f (2 * 0) = 0 := by
    simp [hfdef, Complex.zero_cpow hs0]
  have hshift : ∑' k, f (2 * (k + 1)) = ∑' k, f (2 * k) := by
    have := (hE.tsum_eq_zero_add)
    rw [hf0, zero_add] at this
    exact this.symm
  have hE1 : Summable (fun k => f (2 * (k + 1))) := (summable_nat_add_iff 1).2 hE
  have hT : ∀ k : ℕ, etaT k s = f (2 * k + 1) - f (2 * (k + 1)) := by
    intro k
    have e1 : ((2 * (k:ℝ) + 1 : ℝ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
    have e2 : (((2 * (k:ℝ) + 1) + 1 : ℝ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
    unfold etaT
    rw [e1, e2, Complex.cpow_neg, Complex.cpow_neg]
    simp [hfdef]
  have hP : etaP s = ∑' k, f (2 * k + 1) - ∑' k, f (2 * (k + 1)) := by
    unfold etaP
    rw [← hO.tsum_sub hE1]
    exact tsum_congr (fun k => hT k)
  have h2 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hP, hshift, h2]
  linear_combination hsplit - 2 * hEsum - hz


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

theorem etaP_eq_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    etaP s = (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ etaP ({s : ℂ | 0 < s.re} \ {1}) :=
    (etaP_differentiableOn.mono Set.diff_subset).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s)
      ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have d1 : DifferentiableAt ℂ (fun s : ℂ => (2:ℂ) ^ (1 - s)) z :=
      (differentiableAt_const (1:ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
    exact ((differentiableAt_const (1:ℂ)).sub d1 |>.mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) etaP (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact etaP_eq_of_one_lt z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩


theorem riemannZeta_neg_of_mem_Ioo (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (riemannZeta x).re < 0 ∧ (riemannZeta x).im = 0 := by
  set r : ℕ → ℝ := fun k => (2 * (k:ℝ) + 1) ^ (-x) - ((2 * (k:ℝ) + 1) + 1) ^ (-x) with hr
  have hT : ∀ k : ℕ, etaT k (x:ℂ) = ((r k : ℝ) : ℂ) := by
    intro k
    have a1 : (0:ℝ) ≤ 2 * (k:ℝ) + 1 := by positivity
    have a2 : (0:ℝ) ≤ (2 * (k:ℝ) + 1) + 1 := by positivity
    unfold etaT
    simp only [hr, Complex.ofReal_sub]
    rw [Complex.ofReal_cpow a1, Complex.ofReal_cpow a2]
    simp
  have hrpos : ∀ k : ℕ, 0 < r k := by
    intro k
    have a1 : (0:ℝ) < 2 * (k:ℝ) + 1 := by positivity
    simp only [hr]
    have := Real.rpow_lt_rpow_of_neg a1 (show 2 * (k:ℝ) + 1 < (2 * (k:ℝ) + 1) + 1 by linarith)
      (show -x < 0 by linarith)
    linarith
  have hsumC : Summable (fun k => etaT k (x:ℂ)) := by
    refine Summable.of_norm_bounded (etaT_summable_bound (x/2) (‖(x:ℂ)‖ + 1) (by linarith)) ?_
    intro k
    exact etaT_bound (x:ℂ) (x/2) (‖(x:ℂ)‖ + 1) (by linarith) (by simp; linarith) (by linarith) k
  have hsumR : Summable r := by
    have : Summable (fun k => ((r k : ℝ) : ℂ)) := by simpa [hT] using hsumC
    exact Complex.summable_ofReal.1 this
  have hE : etaP (x:ℂ) = ((∑' k, r k : ℝ) : ℂ) := by
    unfold etaP
    rw [Complex.ofReal_tsum]
    exact tsum_congr hT
  have hepos : 0 < ∑' k, r k := hsumR.tsum_pos (fun k => (hrpos k).le) 0 (hrpos 0)
  have hc : (1:ℝ) < (2:ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : (2:ℂ) ^ (1 - (x:ℂ)) = (((2:ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]
    push_cast; rfl
  have hx1 : (x:ℂ) ≠ 1 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have key := etaP_eq_zeta (x:ℂ) (by simpa using h0) hx1
  rw [hE, h2] at key
  have hcne : (1 - ((2:ℝ) ^ (1 - x) : ℝ) : ℂ) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this; linarith
  have hz : riemannZeta (x:ℂ) = (((∑' k, r k) / (1 - (2:ℝ) ^ (1 - x)) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hcne, mul_comm]
    rw [Complex.ofReal_tsum] at key
    exact key.symm
  rw [hz, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_neg_of_pos_of_neg hepos (by linarith), rfl⟩


open Filter Topology in
/-- THE FULL FLOOR: one fixed ε > 0 such that zeta has NO zero with 0 < Re s < 1 and |Im s| < ε -
    the whole critical strip, critical line included, is zero-free near the real axis. -/
theorem strip_floor_zero_free :
    ∃ ε > 0, ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| < ε → riemannZeta s ≠ 0 := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 1} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 2 := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  set S := {s : ℂ | s ∈ K ∩ riemannZetaZeros ∧ 0 < s.re ∧ s.re < 1}
  have hS : S.Finite := hZ.subset (fun s hs => hs.1)
  have him : ∀ z ∈ S, 0 < |z.im| := by
    intro z hz
    rcases hz with ⟨⟨-, hzz⟩, h0, h1⟩
    rw [abs_pos]
    intro hi
    have hreal : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have := (riemannZeta_neg_of_mem_Ioo z.re h0 h1).1
    have hz0 : riemannZeta z = 0 := hzz
    rw [hreal] at hz0
    rw [hz0] at this
    simp at this
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ S, ε < |z.im| := by
    rw [hS.eventually_all]
    intro z hz
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (him z hz))
  obtain ⟨ε, hε, hεpos⟩ := ((hev.and (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hεpos, fun s h0 h1 hs hz => ?_⟩
  have hmem : s ∈ S := ⟨⟨⟨h0.le, h1.le, (hs.trans hε.2).le⟩, hz⟩, h0, h1⟩
  exact absurd (hε.1 s hmem) (not_lt.mpr hs.le)


/-- the zeros counted: 0 < Re < 1, 0 < Im ≤ T -/
def zset (T : ℝ) : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}

noncomputable def Nz (T : ℝ) : ℕ := (zset T).ncard

theorem zset_finite (T : ℝ) : (zset T).Finite := by
  set K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ |T|} with hK
  have hZ : (K ∩ riemannZetaZeros).Finite := by
    apply IsCompact.inter_riemannZetaZeros_finite
    have hb : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 + |T|, fun s hs => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h0, h1, h2⟩ := hs
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + |T| := by
          have : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
          linarith
    have hc : IsClosed K := by
      refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
      refine IsClosed.inter (isClosed_le Complex.continuous_re continuous_const) ?_
      exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hc hb
  refine hZ.subset ?_
  rintro s ⟨h1, h2, h3, h4, h5⟩
  refine ⟨⟨h1.le, h2.le, ?_⟩, h5⟩
  rw [abs_of_pos h3]; exact h4.trans (le_abs_self T)

theorem Nz_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : Nz T₁ ≤ Nz T₂ := by
  apply Set.ncard_le_ncard _ (zset_finite T₂)
  rintro s ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4.trans h, h5⟩

theorem Nz_floor : ∃ ε > 0, ∀ T : ℝ, T < ε → Nz T = 0 := by
  obtain ⟨ε, hε, H⟩ := strip_floor_zero_free
  refine ⟨ε, hε, fun T hT => ?_⟩
  have : zset T = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact H s h1 h2 (by rw [abs_of_pos h3]; linarith) h5
  simp [Nz, this]

/-- ladder (3): from ONE window hypothesis (the Jensen output: zeros with n < Im ≤ n+1
    number ≤ C log n) the classical bound N(T) ≤ C' T log T for T ≥ 2. -/
theorem Nz_TlogT_of_window
    (hwin : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (Nz ((n:ℝ)+1) : ℝ) ≤ Nz n + C * Real.log n) :
    ∃ C' : ℝ, ∀ T : ℝ, 2 ≤ T → (Nz T : ℝ) ≤ C' * T * Real.log T := by
  obtain ⟨C0, hC0⟩ := hwin
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hwin' : ∀ n : ℕ, 2 ≤ n → (Nz ((n:ℝ)+1) : ℝ) ≤ Nz n + C * Real.log n := by
    intro n hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have := hC0 n hn
    nlinarith [le_max_left C0 0]
  have hind : ∀ k : ℕ, (Nz ((k+2 : ℕ):ℝ) : ℝ) ≤ Nz 2 + C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) := by
    intro k
    induction k with
    | zero =>
      have : 0 ≤ C * ((0+2:ℕ):ℝ) * Real.log ((0+2:ℕ):ℝ) := by
        apply mul_nonneg (mul_nonneg hC (by positivity)); apply Real.log_nonneg; norm_num
      norm_num at this ⊢; linarith
    | succ k ih =>
      have h1 := hwin' (k+2) (by omega)
      have e : (((k+1+2 : ℕ)) : ℝ) = ((k+2 : ℕ):ℝ) + 1 := by push_cast; ring
      rw [e]
      have hlk : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (((k+2:ℕ):ℝ)+1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
      have : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) + C * Real.log ((k+2:ℕ):ℝ)
          ≤ C * (((k+2:ℕ):ℝ)+1) * Real.log (((k+2:ℕ):ℝ)+1) := by
        have hp : (0:ℝ) ≤ ((k+2:ℕ):ℝ) + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hlk (mul_nonneg hC hp)
        nlinarith
      linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Nz 2 : ℝ) / Real.log 2 + 4 * C, fun T hT => ?_⟩
  have hTlog : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlT : 0 < Real.log T := lt_of_lt_of_le hl2 hTlog
  have hn2 : 2 ≤ ⌈T⌉₊ := by
    have : (2:ℝ) ≤ ⌈T⌉₊ := le_trans hT (Nat.le_ceil T)
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, ⌈T⌉₊ = k + 2 := ⟨⌈T⌉₊ - 2, by omega⟩
  have hTn : T ≤ ((k+2:ℕ):ℝ) := by rw [← hk]; exact Nat.le_ceil T
  have hnT : ((k+2:ℕ):ℝ) < T + 1 := by rw [← hk]; exact Nat.ceil_lt_add_one (by linarith)
  have h1 := Nz_mono hTn
  have h2 := hind k
  have hn2T : ((k+2:ℕ):ℝ) ≤ 2 * T := by linarith
  have hlogn : Real.log ((k+2:ℕ):ℝ) ≤ 2 * Real.log T := by
    have : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) hn2T
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hA : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) ≤ 4 * C * T * Real.log T := by
    have := mul_le_mul hn2T hlogn hl0 (by linarith)
    nlinarith
  have hB : (Nz 2 : ℝ) ≤ (Nz 2 : ℝ) / Real.log 2 * T * Real.log T := by
    have hN : (0:ℝ) ≤ Nz 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    have : Real.log 2 ≤ T * Real.log T := by nlinarith
    nlinarith
  have h1' : (Nz T : ℝ) ≤ Nz ((k+2:ℕ):ℝ) := by exact_mod_cast h1
  nlinarith

#print axioms zset_finite
#print axioms Nz_mono
#print axioms Nz_floor
#print axioms Nz_TlogT_of_window
