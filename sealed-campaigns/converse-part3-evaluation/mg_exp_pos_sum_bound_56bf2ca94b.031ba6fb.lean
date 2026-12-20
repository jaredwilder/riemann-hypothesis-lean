import Mathlib

theorem mg_exp_pos_sum_bound_56bf2ca94b (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.exp x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
