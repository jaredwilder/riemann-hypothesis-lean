import Mathlib

theorem mg_real_cos_arg_0aac345767 (x u : ℝ) : Complex.cos ((x : ℂ) * (u : ℂ)) = ((Real.cos (x * u) : ℝ) : ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
