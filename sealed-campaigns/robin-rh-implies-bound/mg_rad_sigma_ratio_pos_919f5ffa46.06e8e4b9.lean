import Mathlib

theorem mg_rad_sigma_ratio_pos_919f5ffa46 (n : ℕ) (hn : 0 < n) : (0 : ℝ) < ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
