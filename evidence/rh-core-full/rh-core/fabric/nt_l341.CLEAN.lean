import Mathlib

open Complex in
lemma nt_term_split (f : ℕ → ℂ) (σ τ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term f ((σ:ℂ) + (τ:ℂ) * Complex.I) n =
      f n * (((n:ℝ) ^ (-σ) : ℝ) : ℂ) * (n:ℂ) ^ (-((τ:ℂ) * Complex.I)) := by
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.cpow_add _ _ hnc]
  push_cast
  rw [Complex.cpow_neg, Complex.cpow_neg]
  field_simp

lemma nt_341_pt (w : ℂ) (hw : ‖w‖ ≤ 1) : 0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply] at h
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hre : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [pow_two, Complex.mul_re]
  rw [hre]
  nlinarith [sq_nonneg (1 + w.re)]

lemma nt_LFunction_logderiv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n : ℕ => χ (n : ZMod N)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [hev.deriv_eq, hev.eq_of_nhds, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

/-- The 3-4-1 inequality for a Dirichlet character (ζ in the 3-slot). -/
theorem L_logderiv_341 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + (t:ℂ) * Complex.I) /
          DirichletCharacter.LFunction χ ((σ:ℂ) + (t:ℂ) * Complex.I)).re
      + (-deriv (DirichletCharacter.LFunction (χ ^ 2)) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) /
          DirichletCharacter.LFunction (χ ^ 2) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I)).re := by
  set Λ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hΛ
  have h0s : 1 < ((σ:ℂ)).re := by simpa using hσ
  have h1s : 1 < ((σ:ℂ) + (t:ℂ) * Complex.I).re := by simpa using hσ
  have h2s : 1 < ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I).re := by simpa using hσ
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h0s,
    nt_LFunction_logderiv χ h1s, nt_LFunction_logderiv (χ ^ 2) h2s]
  have S0 := ArithmeticFunction.LSeriesSummable_vonMangoldt h0s
  have S1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h1s
  have S2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) h2s
  unfold LSeries
  rw [Complex.re_tsum S0, Complex.re_tsum S1, Complex.re_tsum S2, ← tsum_mul_left, ← tsum_mul_left]
  have R0 : Summable (fun n => 3 * (LSeries.term Λ (σ:ℂ) n).re) :=
    (S0.mapL Complex.reCLM).mul_left 3
  have R1 : Summable (fun n => 4 * (LSeries.term ((fun n : ℕ => χ (n : ZMod N)) * Λ)
      ((σ:ℂ) + (t:ℂ) * Complex.I) n).re) := (S1.mapL Complex.reCLM).mul_left 4
  have R2 : Summable (fun n => (LSeries.term ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ)
      ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) n).re) := S2.mapL Complex.reCLM
  rw [← R0.tsum_add R1, ← (R0.add R1).tsum_add R2]
  refine tsum_nonneg (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' := hn.ne'
  set v : ℂ := (n:ℂ) ^ (-((t:ℂ) * Complex.I)) with hv
  set u : ℝ := (n:ℝ) ^ (-σ) with hu
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn'
  have hv2 : (n:ℂ) ^ (-(((2 * t : ℝ):ℂ) * Complex.I)) = v ^ 2 := by
    rw [hv, pow_two, ← Complex.cpow_add _ _ hnc]; push_cast; ring_nf
  have hvn : ‖v‖ = 1 := by
    rw [hv, show (n:ℂ) = ((n:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have t0 : LSeries.term Λ (σ:ℂ) n = Λ n * (u:ℂ) := by
    have := nt_term_split Λ σ 0 n hn'
    simpa using this
  have t1 := nt_term_split ((fun n : ℕ => χ (n : ZMod N)) * Λ) σ t n hn'
  have t2 := nt_term_split ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ) σ (2 * t) n hn'
  rw [hv2] at t2
  rw [← hv] at t1
  show 0 ≤ 3 * (LSeries.term Λ (σ:ℂ) n).re
    + 4 * (LSeries.term ((fun n : ℕ => χ (n : ZMod N)) * Λ) ((σ:ℂ) + (t:ℂ) * Complex.I) n).re
    + (LSeries.term ((fun n : ℕ => (χ ^ 2) (n : ZMod N)) * Λ) ((σ:ℂ) + ((2 * t : ℝ):ℂ) * Complex.I) n).re
  rw [t0, t1, t2]
  simp only [Pi.mul_apply, MulChar.pow_apply' χ two_ne_zero]
  set w : ℂ := χ n * v with hw
  have hwn : ‖w‖ ≤ 1 := by
    rw [hw, norm_mul, hvn, mul_one]; exact DirichletCharacter.norm_le_one χ _
  have hL : (0:ℝ) ≤ ArithmeticFunction.vonMangoldt n * u :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have e1 : χ n * Λ n * (u:ℂ) * v = ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) * w := by
    rw [hw, hΛ]; push_cast; ring
  have e2 : χ n ^ 2 * Λ n * (u:ℂ) * v ^ 2 =
      ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) * w ^ 2 := by
    rw [hw, hΛ]; push_cast; ring
  have e0' : Λ n * (u:ℂ) = ((ArithmeticFunction.vonMangoldt n * u : ℝ) : ℂ) := by
    rw [hΛ]; push_cast; ring
  rw [e1, e2, e0', Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have := mul_nonneg hL (nt_341_pt w hwn)
  nlinarith

#print axioms L_logderiv_341
