import Mathlib

theorem mg_ea_cast_mul_real_61e7b603cc (a b : ℝ) : ((a:ℝ):ℂ) * ((b:ℝ):ℂ) = ((a*b:ℝ):ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
