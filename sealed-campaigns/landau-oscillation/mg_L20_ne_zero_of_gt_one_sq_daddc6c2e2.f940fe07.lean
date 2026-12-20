import Mathlib

theorem mg_L20_ne_zero_of_gt_one_sq_daddc6c2e2  : ∀ s : ℂ, 1 < s.re → (1 : ℝ) < s.re ^ 4 ∨ s.re ^ 4 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
