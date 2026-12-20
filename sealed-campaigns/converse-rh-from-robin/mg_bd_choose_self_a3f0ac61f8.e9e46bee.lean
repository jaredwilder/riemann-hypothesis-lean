import Mathlib

theorem mg_bd_choose_self_a3f0ac61f8 (k : ℕ) : Nat.choose k k = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
