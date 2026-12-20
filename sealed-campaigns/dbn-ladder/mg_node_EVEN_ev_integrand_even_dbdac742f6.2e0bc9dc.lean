import Mathlib

theorem mg_node_EVEN_ev_integrand_even_dbdac742f6 (lam : ℝ) (z : ℂ) (u : ℝ) : ((Real.exp (lam * u^2) * dbPhi u : ℝ) : ℂ) * Complex.cos (-z * (u:ℂ)) = ((Real.exp (lam * u^2) * dbPhi u : ℝ) : ℂ) * Complex.cos (z * (u:ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
