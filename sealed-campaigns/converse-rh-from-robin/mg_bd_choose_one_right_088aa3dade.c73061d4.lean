import Mathlib

theorem mg_bd_choose_one_right_088aa3dade (k : ℕ) : Nat.choose k 1 = k := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
