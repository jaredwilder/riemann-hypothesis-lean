import Mathlib

theorem mg_bd_choose_zero_7664c3b4c1 (k : ℕ) : Nat.choose k 0 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
