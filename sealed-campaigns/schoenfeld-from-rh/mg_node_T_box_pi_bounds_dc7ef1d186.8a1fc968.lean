import Mathlib

theorem mg_node_T_box_pi_bounds_dc7ef1d186  : 3 < Real.pi ∧ Real.pi ≤ 4 := by
  refine ⟨?_, ?_⟩
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [Real.pi_gt_three, Real.pi_le_four]); done) | ((intros; positivity); done))
