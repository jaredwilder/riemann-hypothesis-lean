import Mathlib

theorem mg_node_EVEN_even_integrand_9e2c594ce2 (lam : ℝ) (z : ℂ) (u : ℝ) : ((Real.exp (lam * u ^ 2) * dbPhi u : ℝ) : ℂ) * Complex.cos ((-z) * (u : ℂ)) = ((Real.exp (lam * u ^ 2) * dbPhi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
