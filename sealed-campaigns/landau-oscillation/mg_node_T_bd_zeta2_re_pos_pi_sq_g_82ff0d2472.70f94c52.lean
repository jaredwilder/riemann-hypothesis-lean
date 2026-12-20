import Mathlib

theorem mg_node_T_bd_zeta2_re_pos_pi_sq_g_82ff0d2472  : 9 < Real.pi ^ 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; positivity); done))
