import Mathlib

theorem mg_radical_mertens_shrunk_d8f4cab752  : ∀ x ∈ Finset.Icc 4 10, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
