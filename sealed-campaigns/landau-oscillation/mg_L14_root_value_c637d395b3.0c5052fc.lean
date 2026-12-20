import Mathlib

theorem mg_L14_root_value_c637d395b3  : ∀ x : ℝ, x = 1 → x ^ 2 - 2 * x + 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
