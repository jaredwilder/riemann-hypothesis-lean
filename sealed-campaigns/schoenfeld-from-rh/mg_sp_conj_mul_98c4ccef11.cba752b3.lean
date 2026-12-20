import Mathlib

theorem mg_sp_conj_mul_98c4ccef11 (x y : ℂ) : starRingEnd ℂ (x * y) = starRingEnd ℂ x * starRingEnd ℂ y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
