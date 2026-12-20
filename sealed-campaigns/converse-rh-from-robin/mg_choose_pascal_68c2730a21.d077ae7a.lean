import Mathlib

theorem mg_choose_pascal_68c2730a21 (k j : ℕ) : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
