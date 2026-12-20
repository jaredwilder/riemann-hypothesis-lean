import Mathlib

theorem mg_node_EVEN_ev_integrand_fun_con_70b807aaab (lam : ℝ) (z : ℂ) : (fun u : ℝ => ((Real.exp (lam * u^2) * dbPhi u : ℝ) : ℂ) * Complex.cos (-z * (u:ℂ))) = (fun u : ℝ => ((Real.exp (lam * u^2) * dbPhi u : ℝ) : ℂ) * Complex.cos (z * (u:ℂ))) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
