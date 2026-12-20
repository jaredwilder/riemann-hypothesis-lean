import Mathlib

theorem mg_L14_root_value_b167eb4a31  : ∀ x : ℝ, x = 1 → x ^ 4 - 2 * x + 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
