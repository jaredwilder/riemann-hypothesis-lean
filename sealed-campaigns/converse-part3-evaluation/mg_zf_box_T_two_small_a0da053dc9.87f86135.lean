import Mathlib

theorem mg_zf_box_T_two_small_a0da053dc9  : ∀ n ∈ Finset.range 12, Nat.choose 2 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
