import Mathlib

theorem mg_zf_T_next_shrunk_2f5059c988  : ∀ n ∈ Finset.Icc 1 10, Nat.Prime n ∨ ¬ Nat.Prime n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
