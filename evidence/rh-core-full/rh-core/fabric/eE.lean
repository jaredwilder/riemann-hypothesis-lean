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
  set f : ℕ → ℂ := fun n => 1 / ((n:ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h := (Complex.summable_one_div_nat_cpow (p := s)).2 hs
    have := (summable_nat_add_iff 1).2 h
    simpa [hf] using this
  have he : Summable fun k => f (2 * k) :=
    hsum.comp_injective (fun a b h => by simpa using h)
  have ho : Summable fun k => f (2 * k + 1) :=
    hsum.comp_injective (fun a b h => by simpa using h)
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := tsum_even_add_odd he ho
  have hodd : (fun k => f (2 * k + 1)) = fun k => (2:ℂ) ^ (-s) * f k := by
    funext k
    simp only [hf]
    have : ((↑(2 * k + 1) : ℂ) + 1) = ((2:ℝ):ℂ) * (((k:ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity), Complex.cpow_neg]
    push_cast
    field_simp
  have hT : (fun k => etaT k s) = fun k => f (2 * k) - f (2 * k + 1) := by
    funext k
    simp only [hf, etaT, Complex.cpow_neg]
    push_cast
    simp [one_div]

  have hodd_t : ∑' k, f (2 * k + 1) = (2:ℂ) ^ (-s) * riemannZeta s := by
    rw [hodd, tsum_mul_left, hz]
  unfold etaP
  rw [hT, he.tsum_sub ho]
  have h1s : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [h1s]
  have hZ : riemannZeta s = ∑' k, f (2 * k) + ∑' k, f (2 * k + 1) := hz.trans hsplit.symm
  linear_combination (-(1:ℂ)) * hZ + (-(2:ℂ)) * hodd_t


def etaK : Set ℂ := {s | 0 < s.re} ∩ {s | s.re - s.im < 1}

theorem etaK_isOpen : IsOpen etaK :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const)

theorem etaK_convex : Convex ℝ etaK := by
  apply Convex.inter
  · exact convex_halfSpace_gt Complex.reLm.isLinear 0
  · exact convex_halfSpace_lt (Complex.reLm - Complex.imLm).isLinear 1

theorem etaP_eq_on_K : Set.EqOn etaP (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s) etaK := by
  have hf : AnalyticOnNhd ℂ etaP etaK :=
    (etaP_differentiableOn.mono (fun s hs => hs.1)).analyticOnNhd etaK_isOpen
  have hg : AnalyticOnNhd ℂ (fun s => (1 - (2:ℂ) ^ (1 - s)) * riemannZeta s) etaK := by
    apply DifferentiableOn.analyticOnNhd _ etaK_isOpen
    intro s hs
    have hs1 : s ≠ 1 := by
      rintro rfl; have := hs.2; simp at this
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · exact (differentiableAt_const _).sub
        ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl two_ne_zero))
    · exact differentiableAt_riemannZeta hs1
  have hz0 : (2 + 2 * I : ℂ) ∈ etaK := by
    constructor <;> simp <;> norm_num
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg etaK_convex.isPreconnected hz0
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 + 2 * I : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  filter_upwards [hopen.mem_nhds hmem] with s hs
  exact etaP_eq_of_one_lt s hs


theorem etaP_real_pos (x : ℝ) (h0 : 0 < x) :
    ∃ E : ℝ, 0 < E ∧ etaP (x : ℂ) = (E : ℂ) := by
  set r : ℕ → ℝ := fun k => (2 * (k:ℝ) + 1) ^ (-x) - (2 * (k:ℝ) + 1 + 1) ^ (-x) with hr
  have hrk : ∀ k, ((r k : ℝ) : ℂ) = etaT k (x : ℂ) := by
    intro k
    simp only [hr, etaT]
    push_cast
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  have hsC : Summable (fun k => etaT k (x : ℂ)) := by
    apply Summable.of_norm_bounded (etaT_summable_bound (x/2) (x+1) (by linarith))
    intro k
    exact etaT_bound (x : ℂ) (x/2) (x+1) (by linarith) (by simp; linarith)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; linarith) k
  have hsR : Summable r := by
    rw [← Complex.summable_ofReal]
    simpa [hrk] using hsC
  have hpos : ∀ k, 0 < r k := by
    intro k
    simp only [hr, sub_pos]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
  refine ⟨∑' k, r k, hsR.tsum_pos (fun k => (hpos k).le) 0 (hpos 0), ?_⟩
  unfold etaP
  rw [Complex.ofReal_tsum]
  simp [hrk]

theorem lam01_completed_neg (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (completedRiemannZeta (x : ℂ)).re < 0 := by
  obtain ⟨E, hE, hEq⟩ := etaP_real_pos x h0
  have hK : (x : ℂ) ∈ etaK := ⟨by simpa using h0, by simpa using h1⟩
  have heq := etaP_eq_on_K hK
  simp only at heq
  set F : ℝ := 1 - (2:ℝ) ^ (1 - x) with hF
  have hFneg : F < 0 := by
    have : 1 < (2:ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    simp only [hF]; linarith
  have hFc : (1 - (2:ℂ) ^ (1 - (x:ℂ))) = (F : ℂ) := by
    simp only [hF]; push_cast
    rw [Complex.ofReal_cpow (by norm_num)]; push_cast; ring_nf
  rw [hEq, hFc] at heq
  have hFne : (F : ℂ) ≠ 0 := by exact_mod_cast hFneg.ne
  have hz : riemannZeta (x : ℂ) = ((E / F : ℝ) : ℂ) := by
    push_cast; field_simp; linear_combination heq.symm
  set G : ℝ := Real.pi ^ (-x / 2) * Real.Gamma (x / 2) with hG
  have hGpos : 0 < G := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hGc : Gammaℝ (x : ℂ) = (G : ℂ) := by
    simp only [Gammaℝ, hG]; push_cast
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]; push_cast; ring_nf
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hdef := riemannZeta_def_of_ne_zero hx0
  have hGne : (G : ℂ) ≠ 0 := by exact_mod_cast hGpos.ne'
  rw [hGc, hz] at hdef
  have hL : completedRiemannZeta (x : ℂ) = ((E / F * G : ℝ) : ℂ) := by
    rw [eq_div_iff hGne] at hdef; rw [← hdef]; push_cast; ring
  rw [hL, Complex.ofReal_re]
  have : E / F < 0 := div_neg_of_pos_of_neg hE hFneg
  nlinarith

theorem lam01_real_part_reduction (x : ℝ) (h1 : x ≠ 1) :
    (completedRiemannZeta (x : ℂ)).re
      = (completedRiemannZeta₀ (x : ℂ)).re - 1 / x - 1 / (1 - x) := by
  rw [completedRiemannZeta_eq]
  have e1 : (1 : ℂ) / (x : ℂ) = ((1 / x : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 : ℂ) / (1 - (x : ℂ)) = ((1 / (1 - x) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]

theorem lam01_gap (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (completedRiemannZeta₀ (x : ℂ)).re < 1 / x + 1 / (1 - x) := by
  have hr := lam01_real_part_reduction x (ne_of_lt h1)
  have hn := lam01_completed_neg x h0 h1
  linarith

#print axioms etaK_isOpen
#print axioms etaK_convex
#print axioms etaP_eq_on_K
#print axioms etaP_real_pos
#print axioms lam01_completed_neg
#print axioms lam01_gap
