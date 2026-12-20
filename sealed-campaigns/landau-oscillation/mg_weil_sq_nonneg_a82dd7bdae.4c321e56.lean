import Mathlib

theorem mg_weil_sq_nonneg_a82dd7bdae (a : ℝ) : 0 ≤ a ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
