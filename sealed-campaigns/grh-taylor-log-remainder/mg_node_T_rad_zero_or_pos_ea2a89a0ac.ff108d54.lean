import Mathlib

theorem mg_node_T_rad_zero_or_pos_ea2a89a0ac (x : ℝ) (hx : |x| < 1) : 0 ≤ |x| ^ 2 / (1 - |x|) ∧ 0 < 1 - |x| := by
  refine ⟨?_, ?_⟩
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; positivity); done))
