import Mathlib

theorem mg_node_STRIP_st_affine_le_max_8bb0f910c9 (lam : ℝ) : 1 - 2 * lam ≤ max 0 (1 - 2 * lam) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg (lam - 1), sq_nonneg (lam + 1)]); done) | ((intros; nlinarith [sq_nonneg lam, mul_self_nonneg lam]); done) | ((intros; positivity); done))
