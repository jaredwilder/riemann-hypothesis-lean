import Mathlib

theorem mg_zf_box_T_two_small_fe2d930caf  : ∀ n ∈ Finset.range 6, Nat.choose 2 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
