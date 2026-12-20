import Mathlib

theorem mg_L14_root_value_16a4177a9f  : ∀ x : ℝ, x = 1 → x ^ 1 - 2 * x + 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
