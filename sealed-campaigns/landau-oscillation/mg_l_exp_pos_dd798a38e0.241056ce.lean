import Mathlib

theorem mg_l_exp_pos_dd798a38e0  : ∀ x : ℝ, 0 < Real.exp x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
