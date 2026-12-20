import Mathlib

theorem mg_an_radical_mean_value_square_s_6b37ae6d8b (x : ℝ) (hx : 1 ≤ x) : 0 ≤ x ^ 2 - x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
