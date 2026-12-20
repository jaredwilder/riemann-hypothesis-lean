import Mathlib

theorem mg_zf_box_T_one_small_5c06043de5  : ∀ n ∈ Finset.range 8, Nat.choose 1 n ≤ 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
