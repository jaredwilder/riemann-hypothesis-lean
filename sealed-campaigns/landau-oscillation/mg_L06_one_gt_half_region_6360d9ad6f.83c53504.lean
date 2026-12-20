import Mathlib

theorem mg_L06_one_gt_half_region_6360d9ad6f  : ∀ s : ℂ, 1 < s.re → (1 / 2 : ℝ) < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
