import Mathlib

theorem mg_node_EVEN_even_max_nonneg_bcba24240e (lam : ℝ) : 0 ≤ max 0 (1 - 2 * lam) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg (lam - 1), sq_nonneg (lam + 1)]); done) | ((intros; nlinarith [sq_nonneg lam, mul_self_nonneg lam]); done) | ((intros; positivity); done))
