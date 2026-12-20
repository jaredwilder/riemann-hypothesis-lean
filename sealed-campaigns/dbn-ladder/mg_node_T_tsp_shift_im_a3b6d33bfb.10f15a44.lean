import Mathlib

theorem mg_node_T_tsp_shift_im_a3b6d33bfb (z : ℂ) (c : ℝ) : (z + (c:ℂ)).im = z.im := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg c, sq_nonneg (c - 1), sq_nonneg (c + 1)]); done) | ((intros; nlinarith [sq_nonneg c, mul_self_nonneg c]); done) | ((intros; positivity); done))
