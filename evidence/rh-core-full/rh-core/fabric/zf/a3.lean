
/-- Landau / Borel–Carathéodory local zero-sum lemma (Titchmarsh §3.9 Lemma α, general radii),
  stated for an arbitrary analytic function on a closed disk; no zeta in it. Keeps the
  (nonnegative) zero terms: either all dropped, or one kept. -/
def LandauLemma : Prop :=
  ∀ r1 r2 R : ℝ, 0 < r1 → r1 < r2 → r2 < R → ∃ K : ℝ, ∀ (f : ℂ → ℂ) (s0 : ℂ) (M : ℝ),
    AnalyticOnNhd ℂ f (Metric.closedBall s0 R) → f s0 ≠ 0 →
    (∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) →
    ∀ z : ℂ, ‖z - s0‖ ≤ r1 → (∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) →
      (-deriv f z / f z).re ≤ K * (M + 1) ∧
      ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
        (-deriv f z / f z).re ≤ K * (M + 1) - (1 / (z - ρ)).re

lemma gz_disk_bound (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((2:ℂ) + (γ:ℂ) * I) (9/5),
      ‖gz w‖ ≤ Real.exp (Real.log (250 * |γ|)) * ‖gz ((2:ℂ) + (γ:ℂ) * I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 1/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 4 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      simp
    linarith
  have hwm1 : 1/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ |γ| + 5 := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 5 * |γ| + 26 := by
    have a : 1 / ‖w - 1‖ ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 5 * (|γ| + 4) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
  have hlow := zeta_two_line_lower γ
  have hpi := Real.pi_lt_d2
  have hc : (0.346:ℝ) ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [Real.pi_pos]
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * 0.346 ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (hc.trans hlow) (by norm_num) (norm_nonneg _)
  calc ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := hg
    _ ≤ 250 * |γ| * (|γ| * 0.346) := by nlinarith
    _ ≤ 250 * |γ| * ‖gz s0‖ := by gcongr
