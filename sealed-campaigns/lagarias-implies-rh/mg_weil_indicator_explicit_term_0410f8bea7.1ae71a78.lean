import Mathlib

theorem mg_weil_indicator_explicit_term_0410f8bea7 (p : ℕ) (hp : Nat.Prime p) (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 < x) : 0 ≤ Real.log (p:ℝ) / (p:ℝ)^((k:ℝ)/1) * Real.cos (k * Real.log (p:ℝ) * x)^2 * 0 + Real.log (p:ℝ) / (p:ℝ)^((k:ℝ)/2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
