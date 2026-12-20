import Mathlib

theorem mg_radical_mertens_shrunk_e9590a4066  : ∀ x ∈ Finset.Icc 2 20, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
