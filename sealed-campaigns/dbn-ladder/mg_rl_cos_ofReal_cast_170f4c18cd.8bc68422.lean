import Mathlib

theorem mg_rl_cos_ofReal_cast_170f4c18cd (t : ℝ) : Complex.cos (t:ℂ) = ((Real.cos t:ℝ):ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
