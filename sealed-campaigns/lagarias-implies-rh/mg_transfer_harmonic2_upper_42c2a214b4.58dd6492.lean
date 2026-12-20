import Mathlib

theorem mg_transfer_harmonic2_upper_42c2a214b4  : ∑ k ∈ Finset.Icc (1:ℕ) 1, (1:ℝ)/(k:ℝ) ≤ 1 + (Real.log (((1:ℕ)):ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
