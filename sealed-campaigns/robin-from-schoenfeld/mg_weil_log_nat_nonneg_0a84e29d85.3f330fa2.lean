import Mathlib

theorem mg_weil_log_nat_nonneg_0a84e29d85 (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
