import Mathlib

theorem mg_ev_cos_neg_mul_zero_16d75de8e0 (z : ℂ) : Complex.cos (-z * (0:ℂ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
