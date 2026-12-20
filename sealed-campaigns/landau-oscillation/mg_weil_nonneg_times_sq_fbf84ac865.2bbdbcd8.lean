import Mathlib

theorem mg_weil_nonneg_times_sq_fbf84ac865 (w : ℝ) (hw : 0 ≤ w) (a : ℝ) : 0 ≤ w * a ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
