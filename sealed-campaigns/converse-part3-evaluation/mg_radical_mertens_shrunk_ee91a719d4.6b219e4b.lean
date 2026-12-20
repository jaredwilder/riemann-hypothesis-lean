import Mathlib

theorem mg_radical_mertens_shrunk_ee91a719d4  : ∀ x ∈ Finset.Icc 2 5, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
