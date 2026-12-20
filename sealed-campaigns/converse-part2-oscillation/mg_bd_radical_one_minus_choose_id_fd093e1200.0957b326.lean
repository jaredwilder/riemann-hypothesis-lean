import Mathlib

theorem mg_bd_radical_one_minus_choose_id_fd093e1200 (k : ℕ) : (Nat.choose (k + 1) 1 : ℝ) = (k : ℝ) + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
