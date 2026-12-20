import Mathlib

theorem mg_node_T_li_four_pi_bounds_635051b15c  : 4 < 4 * Real.pi := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; positivity); done))
