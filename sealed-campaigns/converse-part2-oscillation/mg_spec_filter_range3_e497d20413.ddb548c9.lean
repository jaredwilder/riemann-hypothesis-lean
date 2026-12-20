import Mathlib

theorem mg_spec_filter_range3_e497d20413  : Finset.filter Nat.Prime (Finset.range 3) = {2} := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
