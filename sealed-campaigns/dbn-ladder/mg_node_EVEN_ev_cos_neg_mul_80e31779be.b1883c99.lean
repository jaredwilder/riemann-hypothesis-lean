import Mathlib

theorem mg_node_EVEN_ev_cos_neg_mul_80e31779be (z : ℂ) (u : ℝ) : Complex.cos (-z * (u:ℂ)) = Complex.cos (z * (u:ℂ)) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]); done) | ((intros; nlinarith [sq_nonneg u, mul_self_nonneg u]); done) | ((intros; positivity); done))
