import Mathlib

theorem mg_zf_box_T_three_small_d0b64e1eb3  : ∀ n ∈ Finset.range 2, n * n ≤ 18 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
