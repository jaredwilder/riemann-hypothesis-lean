import Mathlib

theorem mg_rl_ofReal_cos_mul_8ad7ad3788 (x u : ℝ) : Complex.cos ((x:ℂ) * (u:ℂ)) = ((Real.cos (x*u) : ℝ) : ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
