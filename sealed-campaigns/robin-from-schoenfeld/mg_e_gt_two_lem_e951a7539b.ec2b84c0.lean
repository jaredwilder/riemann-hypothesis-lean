import Mathlib

theorem mg_e_gt_two_lem_e951a7539b  : (1:ℝ) < Real.exp 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
