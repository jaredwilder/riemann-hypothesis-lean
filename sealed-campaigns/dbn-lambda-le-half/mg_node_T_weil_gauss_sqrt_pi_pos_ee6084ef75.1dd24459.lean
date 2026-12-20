import Mathlib

theorem mg_node_T_weil_gauss_sqrt_pi_pos_ee6084ef75  : 0 < Real.sqrt Real.pi := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; positivity); done))
