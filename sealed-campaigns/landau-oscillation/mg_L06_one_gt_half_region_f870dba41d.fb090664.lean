import Mathlib

theorem mg_L06_one_gt_half_region_f870dba41d  : ∀ s : ℂ, 1 < s.re → (1 / 1 : ℝ) < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
