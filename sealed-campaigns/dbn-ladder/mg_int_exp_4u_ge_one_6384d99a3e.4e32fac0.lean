import Mathlib

theorem mg_int_exp_4u_ge_one_6384d99a3e (u : ℝ) (hu : 0 ≤ u) : 1 ≤ Real.exp (8 * u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
