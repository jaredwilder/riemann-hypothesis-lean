import Mathlib

theorem mg_L01_choose_zero_right_534fef3443  : ∀ k : ℕ, Nat.choose k 0 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
