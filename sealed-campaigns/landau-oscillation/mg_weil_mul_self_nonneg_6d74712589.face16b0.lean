import Mathlib

theorem mg_weil_mul_self_nonneg_6d74712589 (z : ℝ) : 0 ≤ z * z := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
