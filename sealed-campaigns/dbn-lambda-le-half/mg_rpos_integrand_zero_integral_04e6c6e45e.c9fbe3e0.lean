import Mathlib

theorem mg_rpos_integrand_zero_integral_04e6c6e45e (z : ℂ) : (∫ u in Set.Ioi (0:ℝ), (0:ℂ) * Complex.cos (z * u)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
