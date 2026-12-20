import Mathlib

theorem mg_node_T_tsp_real_scalar_im_5ff189ba75 (c : ℝ) (z : ℂ) : (((c:ℝ):ℂ) * z).im = c * z.im := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg c, sq_nonneg (c - 1), sq_nonneg (c + 1)]); done) | ((intros; nlinarith [sq_nonneg c, mul_self_nonneg c]); done) | ((intros; positivity); done))
