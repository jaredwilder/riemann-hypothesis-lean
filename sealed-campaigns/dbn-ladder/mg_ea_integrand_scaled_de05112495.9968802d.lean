import Mathlib

theorem mg_ea_integrand_scaled_de05112495 (A : ℝ) (z : ℂ) (u : ℝ) : ((A:ℝ):ℂ) * Complex.cos (-z * (u:ℂ)) = ((A:ℝ):ℂ) * Complex.cos (z * (u:ℂ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
