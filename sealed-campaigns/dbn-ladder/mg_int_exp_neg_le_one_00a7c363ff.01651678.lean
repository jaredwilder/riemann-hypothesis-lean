import Mathlib

theorem mg_int_exp_neg_le_one_00a7c363ff (u : ℝ) (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
