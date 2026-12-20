import Mathlib

theorem mg_node_EVEN_ev_cos_neg_ofReal_5867cca1c3 (u : ℝ) : Complex.cos (-((u:ℝ):ℂ)) = Complex.cos ((u:ℝ):ℂ) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]); done) | ((intros; nlinarith [sq_nonneg u, mul_self_nonneg u]); done) | ((intros; positivity); done))
