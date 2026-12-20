import Mathlib

theorem mg_node_EVEN_ev_integrand_even_of_f1bcd79b1c (A : ℝ) (z : ℂ) (u : ℝ) : ((A:ℝ):ℂ) * Complex.cos (-z * (u:ℂ)) = ((A:ℝ):ℂ) * Complex.cos (z * (u:ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
