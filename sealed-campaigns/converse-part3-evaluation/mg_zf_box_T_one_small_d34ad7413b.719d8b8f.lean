import Mathlib

theorem mg_zf_box_T_one_small_d34ad7413b  : ∀ n ∈ Finset.range 4, Nat.choose 3 n ≤ 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
