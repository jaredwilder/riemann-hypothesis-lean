import Mathlib

theorem mg_nat_log_nonneg_7a52054b91 (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
