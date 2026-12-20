import Mathlib

theorem mg_zf_box_T_three_small_d9496a56ba  : ∀ n ∈ Finset.range 4, n * n ≤ 9 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
