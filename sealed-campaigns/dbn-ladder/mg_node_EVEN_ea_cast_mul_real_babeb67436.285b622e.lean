import Mathlib

theorem mg_node_EVEN_ea_cast_mul_real_babeb67436 (a b : ℝ) : ((a:ℝ):ℂ) * ((b:ℝ):ℂ) = ((a*b:ℝ):ℂ) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a + 1), sq_nonneg (b + 1), sq_nonneg (a - b), sq_nonneg (a + b)]); done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, mul_self_nonneg a]); done) | ((intros; positivity); done))
