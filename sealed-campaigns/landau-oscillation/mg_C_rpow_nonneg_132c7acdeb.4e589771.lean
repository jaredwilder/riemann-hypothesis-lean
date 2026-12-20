import Mathlib

theorem mg_C_rpow_nonneg_132c7acdeb (C θ x : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) : 0 ≤ C * x ^ θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
