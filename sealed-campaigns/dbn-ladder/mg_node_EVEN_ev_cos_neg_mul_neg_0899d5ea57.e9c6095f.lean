import Mathlib

theorem mg_node_EVEN_ev_cos_neg_mul_neg_0899d5ea57 (z u : ℂ) : Complex.cos (-z * (-u)) = Complex.cos (z * u) := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((norm_num [dbPhi, dbH]); done) | ((simp [dbPhi, dbH]); done) | ((simp only [dbPhi, dbH]; decide); done) | ((intros; positivity); done))
