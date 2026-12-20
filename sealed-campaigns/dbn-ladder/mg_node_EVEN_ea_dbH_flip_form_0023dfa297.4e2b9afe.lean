import Mathlib

theorem mg_node_EVEN_ea_dbH_flip_form_0023dfa297 (lam : ℝ) (z : ℂ) : dbH lam (-z) = ∫ u in Set.Ioi (0:ℝ), ((Real.exp (lam * u^2) * dbPhi u : ℝ) : ℂ) * Complex.cos (z * (-(u:ℂ))) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg lam, sq_nonneg (lam - 1), sq_nonneg (lam + 1)]); done) | ((intros; nlinarith [sq_nonneg lam, mul_self_nonneg lam]); done) | ((intros; positivity); done))
