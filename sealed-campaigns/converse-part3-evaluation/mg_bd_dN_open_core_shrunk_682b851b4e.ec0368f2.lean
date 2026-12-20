import Mathlib

theorem mg_bd_dN_open_core_shrunk_682b851b4e  : ∀ k ∈ Finset.range 4, (Nat.choose (k + 1) 0 : ℕ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
