import Mathlib

theorem mg_weil_ratio_nonneg_d9c89029e2 (x : ℝ) (hx : |x| < 1) : 0 ≤ |x| ^ 1 / (1 - |x|) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
