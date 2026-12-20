import Mathlib

theorem mg_zf_box_T_two_small_d1283127d1  : ∀ n ∈ Finset.range 3, Nat.choose 5 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
