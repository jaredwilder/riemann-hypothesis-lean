import Mathlib

theorem mg_L17_for_x_ge_one_fdb540ef8a  : ∀ x : ℝ, 1 ≤ x → 0 ≤ x ^ 2 - 2 * x + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
