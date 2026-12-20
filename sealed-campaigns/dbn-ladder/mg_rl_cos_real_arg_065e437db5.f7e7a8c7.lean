import Mathlib

theorem mg_rl_cos_real_arg_065e437db5 (x u : ℝ) : Complex.cos ((x*u:ℝ):ℂ) = ((Real.cos (x*u)):ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
