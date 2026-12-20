import Mathlib

theorem mg_h0_one_nonneg_a5c7dd3af7  : (0:ℝ) ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
