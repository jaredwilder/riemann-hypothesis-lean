import Mathlib

theorem mg_node_EVEN_ev_integrand_even_of_29d26234dc (A : ℝ) (z : ℂ) (u : ℝ) : ((A:ℝ):ℂ) * Complex.cos (-z * (u:ℂ)) = ((A:ℝ):ℂ) * Complex.cos (z * (u:ℂ)) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg A, sq_nonneg u, sq_nonneg (A - 1), sq_nonneg (u - 1), sq_nonneg (A + 1), sq_nonneg (u + 1), sq_nonneg (A - u), sq_nonneg (A + u)]); done) | ((intros; nlinarith [sq_nonneg A, sq_nonneg u, mul_self_nonneg A]); done) | ((intros; positivity); done))
