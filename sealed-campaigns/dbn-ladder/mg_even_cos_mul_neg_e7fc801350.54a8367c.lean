import Mathlib

theorem mg_even_cos_mul_neg_e7fc801350 (z u : ℂ) : Complex.cos (z * -u) = Complex.cos (z * u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
