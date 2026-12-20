import Mathlib

theorem mg_L06_one_gt_half_region_d5a5905e50  : ∀ s : ℂ, 1 < s.re → (1 / 4 : ℝ) < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
