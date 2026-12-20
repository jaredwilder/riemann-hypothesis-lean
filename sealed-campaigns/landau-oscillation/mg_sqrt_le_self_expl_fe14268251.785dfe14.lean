import Mathlib

theorem mg_sqrt_le_self_expl_fe14268251 (x : ℝ) (hx : 2 ≤ x) : x ^ (1 / 1 : ℝ) ≤ x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
