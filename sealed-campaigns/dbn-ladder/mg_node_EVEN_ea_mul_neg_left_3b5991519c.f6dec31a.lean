import Mathlib

theorem mg_node_EVEN_ea_mul_neg_left_3b5991519c (z : ℂ) (u : ℝ) : -z * (u:ℂ) = -((z:ℂ) * (u:ℂ)) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]); done) | ((intros; nlinarith [sq_nonneg u, mul_self_nonneg u]); done) | ((intros; positivity); done))
