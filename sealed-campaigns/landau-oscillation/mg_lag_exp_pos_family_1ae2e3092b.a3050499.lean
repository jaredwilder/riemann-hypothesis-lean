import Mathlib

theorem mg_lag_exp_pos_family_1ae2e3092b  : ∀ n : ℕ, 0 < Real.exp (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
