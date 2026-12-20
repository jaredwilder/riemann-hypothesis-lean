import Mathlib

theorem mg_sp_harm_one_d7e01ec19f  : (∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
