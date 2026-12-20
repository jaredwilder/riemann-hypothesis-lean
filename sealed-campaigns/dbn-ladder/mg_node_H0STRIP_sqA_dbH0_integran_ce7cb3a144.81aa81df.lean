import Mathlib

theorem mg_node_H0STRIP_sqA_dbH0_integran_ce7cb3a144 (z : ℂ) : dbH 0 z = ∫ u in Set.Ioi (0:ℝ), ((dbPhi u : ℝ) : ℂ) * Complex.cos (z * u) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg dbPhi, sq_nonneg u, sq_nonneg (dbPhi - 1), sq_nonneg (u - 1), sq_nonneg (dbPhi + 1), sq_nonneg (u + 1), sq_nonneg (dbPhi - u), sq_nonneg (dbPhi + u)]); done) | ((intros; nlinarith [sq_nonneg dbPhi, sq_nonneg u, mul_self_nonneg dbPhi]); done) | ((intros; positivity); done))
