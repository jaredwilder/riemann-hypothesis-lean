import Mathlib

theorem mg_weil_finite_sum_sq_b6a3a4749c (v : Fin 3 → ℝ) : 0 ≤ ∑ i, (v i) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
